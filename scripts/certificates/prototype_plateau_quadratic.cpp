// Untrusted generator/pilot for the Lean Section6 endpoint checker.
// Adapted from our independent replay; proof correctness is supplied by Lean.
// Fixed-point outward interval arithmetic at scale 2^24, using int128 products.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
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
  return (C2*Iv::rat(q0*q0+q1*q1+q2*q2)-en).hi<0;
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
  if((d0*d1*d2-two*o01*o02*o12-d0*square(o12)-d1*square(o02)-d2*square(o01)).hi<0)return true;
  return reject_quadratic(g,a0,a1,b0,b1,f0,f1);
}

struct Box { std::array<Iv,6> v; int depth; };
int main(int argc,char**argv) {
  // Exact constants A0=10000/19241 and ell=343889/1214100.
  const I64 cmin_num = -20000LL*1214100 + 343889LL*19241;
  const I64 cmin_den = 19241LL*1214100;
  const Iv cmin=Iv::rat(cmin_num,cmin_den), cmax=Iv::rat(-343889,1214100);
  std::cout << "{\"scale\":4294967296,\"slabs\":[";
  bool first=true;
  for(int j=0;j<10;j++) {
    if(argc>1 && j!=std::stoi(argv[1])) continue;
    Iv xl=Iv::rat(41+5*j,100), xh=Iv::rat(46+5*j,100);
    Iv bl=Iv::rat(41,100), bh=Iv::rat(97,100);
    Box root;
    root.v={Iv{xl.lo,xh.hi},Iv{bl.lo,bh.hi},Iv{-S,S},Iv{cmin.lo,cmax.hi},Iv{-S,S},Iv{-S,S}};
    root.depth=0;
    std::vector<Box> stack={root};
    std::array<I64,4> counts={0,0,0,0};
    int maxdepth=0;
    I64 visited=0;
    while(!stack.empty()) {
      Box b=stack.back(); stack.pop_back(); ++visited;
      maxdepth=std::max(maxdepth,b.depth);
      if(b.v[1].hi<b.v[0].lo) { ++counts[0]; continue; }
      auto v=b.v;
      v[0].hi=std::min(v[0].hi,v[1].hi);
      v[1].lo=std::max(v[1].lo,v[0].lo);
      Iv x=v[0], beta=v[1], a=v[2], c=v[3], e=v[4], g=v[5];
      if(reject_matrix(g,one,a,one,beta,c,e)) { ++counts[1]; continue; }
      Iv gs=square(x)*g/beta, as=x*a/beta, cs=c/x, es=e/(x*beta);
      if(!clip_unit(gs) || !clip_unit(as) || !clip_unit(cs) || !clip_unit(es)) { ++counts[2]; continue; }
      if(reject_matrix(gs,x,as,one,one,cs,es)) { ++counts[3]; continue; }
      int k=0;
      for(int q=1;q<6;q++) if(b.v[q].hi-b.v[q].lo>b.v[k].hi-b.v[k].lo) k=q;
      I64 mid=fd((I128)b.v[k].lo+b.v[k].hi,2);
      if(mid<=b.v[k].lo || mid>=b.v[k].hi) throw std::runtime_error("unrejected atomic box");
      Box left=b,right=b; left.v[k].hi=mid; right.v[k].lo=mid;
      ++left.depth; ++right.depth;
      stack.push_back(right); stack.push_back(left);
    }
    if(!first) std::cout << ","; first=false;
    std::cout << "{\"slab\":"<<j<<",\"beta_before_x\":"<<counts[0]<<",\"first_matrix\":"<<counts[1]<<",\"empty_transformed\":"<<counts[2]<<",\"second_matrix\":"<<counts[3]<<",\"max_depth\":"<<maxdepth<<",\"visited\":"<<visited<<"}" << std::flush;
    std::cerr << "slab "<<j<<" finished; "<<visited<<" boxes, depth "<<maxdepth<<"\n";
  }
  std::cout << "],\"all_boxes_rejected\":true}\n";
}
