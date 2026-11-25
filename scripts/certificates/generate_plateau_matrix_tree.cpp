// Untrusted generator/pilot for the Lean Section6 endpoint checker.
// Adapted from our independent replay; proof correctness is supplied by Lean.
// Fixed-point outward interval arithmetic at scale 2^24, using int128 products.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using I64 = std::int64_t;
using I128 = __int128_t;
constexpr I64 S = 1LL << 32;

I64 fd(I128 a, I128 b) {
  if (b<=0) throw std::runtime_error("nonpositive denominator");
  I128 q=a/b, r=a%b;
  if(r<0) --q;
  return (I64)q;
}
I64 cd(I128 a, I128 b) { return -fd(-a,b); }
struct Iv {
  I64 lo,hi;
  static Iv rat(I64 a,I64 b=1) { return {fd((I128)a*S,b),cd((I128)a*S,b)}; }
};
Iv operator+(Iv a,Iv b) { return {a.lo+b.lo,a.hi+b.hi}; }
Iv operator-(Iv a,Iv b) { return {a.lo-b.hi,a.hi-b.lo}; }
Iv operator*(Iv a,Iv b) {
  std::array<I128,4> x={(I128)a.lo*b.lo,(I128)a.lo*b.hi,(I128)a.hi*b.lo,(I128)a.hi*b.hi};
  return {fd(*std::min_element(x.begin(),x.end()),S),cd(*std::max_element(x.begin(),x.end()),S)};
}
Iv operator/(Iv a,Iv b) {
  if (b.lo<=0) throw std::runtime_error("division across zero");
  Iv inv={fd((I128)S*S,b.hi),cd((I128)S*S,b.lo)};
  return a*inv;
}

Iv square(Iv a) {
  I128 p=(I128)a.lo*a.lo, q=(I128)a.hi*a.hi;
  return {(a.lo<=0 && a.hi>=0)?0:fd(std::min(p,q),S),cd(std::max(p,q),S)};
}
bool clip_unit(Iv &a) { a.lo=std::max(a.lo,-S); a.hi=std::min(a.hi,S); return a.lo<=a.hi; }
Iv C2=Iv::rat(29241,10000), one=Iv::rat(1), two=Iv::rat(2);


I64 chosen_q[3];

bool reject_quadratic(Iv g,Iv a0,Iv a1,Iv b0,Iv b1,Iv f0,Iv f1) {
  auto mid=[](Iv v){return (double(v.lo)+double(v.hi))/(2*S);};
  double gg=mid(g), aa0=mid(a0),aa1=mid(a1),bb0=mid(b0),bb1=mid(b1),ff0=mid(f0),ff1=mid(f1);
  double m[7][3]={{gg,0,0},{aa0,0,0},{aa1,gg,0},{bb0,aa0,0},{bb1,aa1,gg},{ff0,bb0,aa0},{ff1,bb1,aa1}};
  double G[3][3]={{0}}; for(int k=0;k<7;k++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)G[i][j]+=m[k][i]*m[k][j];
  double best=-1, w[3]={0};
  for(int seed=0;seed<3;seed++){
    double v[3]={0};v[seed]=1;
    for(int k=0;k<12;k++) { double u[3]={0},z=0;for(int i=0;i<3;i++){for(int j=0;j<3;j++)u[i]+=G[i][j]*v[j];z=std::max(z,std::abs(u[i]));}for(int i=0;i<3;i++)v[i]=u[i]/z; }
    double t=0,n=0;for(int i=0;i<3;i++){n+=v[i]*v[i];for(int j=0;j<3;j++)t+=v[i]*G[i][j]*v[j];}
    if(t/n>best){best=t/n;for(int i=0;i<3;i++)w[i]=v[i];}
  }
  I64 q0=std::llround(32*w[0]),q1=std::llround(32*w[1]),q2=std::llround(32*w[2]);
  Iv v0=Iv::rat(q0),v1=Iv::rat(q1),v2=Iv::rat(q2);
  Iv out[7]={g*v0,a0*v0,a1*v0+g*v1,b0*v0+a0*v1,b1*v0+a1*v1+g*v2,f0*v0+b0*v1+a0*v2,f1*v0+b1*v1+a1*v2};
  Iv en=Iv::rat(0);for(auto v:out)en=en+square(v);
  if((C2*Iv::rat(q0*q0+q1*q1+q2*q2)-en).hi<0){chosen_q[0]=q0;chosen_q[1]=q1;chosen_q[2]=q2;return true;}
  return false;
}
bool reject_matrix(Iv g,Iv a0,Iv a1,Iv b0,Iv b1,Iv f0,Iv f1) {
  Iv d2=C2-square(g)-(square(a0)+square(a1));
  Iv d1=d2-(square(b0)+square(b1));
  Iv d0=d1-(square(f0)+square(f1));
  if(d0.hi<0 || d1.hi<0 || d2.hi<0) return true;
  d0.lo=std::max((I64)0,d0.lo); d1.lo=std::max((I64)0,d1.lo); d2.lo=std::max((I64)0,d2.lo);
  Iv o12=g*a1+a0*b0+a1*b1;
  Iv o01=o12+b0*f0+b1*f1;
  Iv o02=g*b1+a0*f0+a1*f1;
  if((d0*d1-square(o01)).hi<0 || (d0*d2-square(o02)).hi<0 || (d1*d2-square(o12)).hi<0) return true;
  return (d0*d1*d2-two*o01*o02*o12-d0*square(o12)-d1*square(o02)-d2*square(o01)).hi<0;
}

struct Box { std::array<Iv,6> v; int depth; };

struct Node {
  int mode=0,axis=0,lower=0,upper=0;
  I64 q[3]={0};
};
std::vector<Node> tree;
int max_depth=0;
int search(Box b){
  int id=tree.size();tree.push_back(Node{});
  max_depth=std::max(max_depth,b.depth);
  if(b.depth>45)throw std::runtime_error("unresolved deep box");
  if(b.v[1].hi<b.v[0].lo)return id;
  auto v=b.v;v[0].hi=std::min(v[0].hi,v[1].hi);v[1].lo=std::max(v[1].lo,v[0].lo);
  Iv x=v[0],beta=v[1],a=v[2],c=v[3],e=v[4],g=v[5];
  if(reject_matrix(g,one,a,one,beta,c,e))return id;
  if(reject_quadratic(g,one,a,one,beta,c,e)){
    tree[id].mode=1;for(int i=0;i<3;i++)tree[id].q[i]=chosen_q[i];return id;
  }
  Iv gs=square(x)*g/beta,as=x*a/beta,cs=c/x,es=e/(x*beta);
  if(!clip_unit(gs)||!clip_unit(as)||!clip_unit(cs)||!clip_unit(es))return id;
  if(reject_matrix(gs,x,as,one,one,cs,es))return id;
  if(reject_quadratic(gs,x,as,one,one,cs,es)){
    tree[id].mode=2;for(int i=0;i<3;i++)tree[id].q[i]=chosen_q[i];return id;
  }
  int k=0;for(int i=1;i<6;i++)if(b.v[i].hi-b.v[i].lo>b.v[k].hi-b.v[k].lo)k=i;
  I64 mid=fd((I128)b.v[k].lo+b.v[k].hi,2);
  if(mid<=b.v[k].lo||mid>=b.v[k].hi)throw std::runtime_error("unresolved atomic box");
  Box left=b,right=b;left.v[k].hi=mid;right.v[k].lo=mid;left.depth++;right.depth++;
  tree[id].mode=3;tree[id].axis=k;
  int lo=search(left),hi=search(right);tree[id].lower=lo;tree[id].upper=hi;return id;
}
void emit(std::ostream &out,int id){
  auto t=tree[id];
  if(t.mode==0){out<<"(.leaf .ordinary)";return;}
  if(t.mode==1||t.mode==2){out<<"(.leaf (."<<(t.mode==1?"first":"second")<<" ⟨"<<t.q[0]<<","<<t.q[1]<<","<<t.q[2]<<"⟩))";return;}
  out<<"(.node "<<t.axis<<"\n ";emit(out,t.lower);out<<"\n ";emit(out,t.upper);out<<")";
}
int main(int argc,char**argv){
  if(argc<2)throw std::runtime_error("expected Lean certificate output directory");
  const I64 cmin_num=-20000LL*1214100+343889LL*19241,cmin_den=19241LL*1214100;
  Iv cmin=Iv::rat(cmin_num,cmin_den),cmax=Iv::rat(-343889,1214100);
  std::cout<<"{\"scale_exponent\":32,\"slabs\":[";
  for(int j=0;j<10;j++){
    Iv xl=Iv::rat(41+5*j,100),xh=Iv::rat(46+5*j,100),bl=Iv::rat(41,100),bh=Iv::rat(97,100);
    Box b;b.v={Iv{xl.lo,xh.hi},Iv{bl.lo,bh.hi},Iv{-S,S},Iv{cmin.lo,cmax.hi},Iv{-S,S},Iv{-S,S}};b.depth=0;
    tree.clear();max_depth=0;search(b);
    std::array<int,4> cnt={0,0,0,0};for(auto t:tree)cnt[t.mode]++;
    std::ostringstream suffix;suffix<<std::setw(2)<<std::setfill('0')<<j;
    std::string file=std::string(argv[1])+"/PlateauMatrixSlab"+suffix.str()+".lean";
    std::ofstream out(file);
    out<<"/- Untrusted rational witness tree; the theorem below is checked by Lean's kernel. -/\n";
    out<<"import Erdos513.Certificates.PlateauMatrixCertificate\n\n";
    out<<"set_option maxHeartbeats 0\nset_option maxRecDepth 300000\nset_option Elab.async false\n\n";
    out<<"namespace Erdos513.Certificates.PlateauMatrixCertificate\n\n";
    out<<"def tree"<<suffix.str()<<" : Tree :=\n";emit(out,0);out<<"\n\n";
    out<<"theorem slab"<<suffix.str()<<"_checked : tree"<<suffix.str()<<".check (PlateauMatrixChecker.initial "<<j<<")=true := by decide +kernel\n\n";
    out<<"end Erdos513.Certificates.PlateauMatrixCertificate\n";
    if(j)std::cout<<",";
    std::cout<<"{\"slab\":"<<j<<",\"nodes\":"<<tree.size()<<",\"depth\":"<<max_depth<<",\"ordinary\":"<<cnt[0]<<",\"first_witness\":"<<cnt[1]<<",\"second_witness\":"<<cnt[2]<<",\"splits\":"<<cnt[3]<<"}";
    std::cerr<<"slab "<<j<<": "<<tree.size()<<" nodes, "<<cnt[1]+cnt[2]<<" quadratic witnesses\n";
  }
  std::cout<<"]}\n";
}
