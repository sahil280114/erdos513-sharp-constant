// Independent replay of Section 6; no author-supplied code is executed.
// Fixed-point outward interval arithmetic at scale 2^24, using int128 products.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using I64 = std::int64_t;
using I128 = __int128_t;
constexpr I64 S = 1LL << 24;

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
  std::array<I64,4> lower={fd((I128)a.lo*S,b.lo),fd((I128)a.lo*S,b.hi),fd((I128)a.hi*S,b.lo),fd((I128)a.hi*S,b.hi)};
  std::array<I64,4> upper={cd((I128)a.lo*S,b.lo),cd((I128)a.lo*S,b.hi),cd((I128)a.hi*S,b.lo),cd((I128)a.hi*S,b.hi)};
  return {*std::min_element(lower.begin(),lower.end()),*std::max_element(upper.begin(),upper.end())};
}
Iv square(Iv a) {
  I128 p=(I128)a.lo*a.lo, q=(I128)a.hi*a.hi;
  return {(a.lo<=0 && a.hi>=0)?0:fd(std::min(p,q),S),cd(std::max(p,q),S)};
}
bool clip_unit(Iv &a) { a.lo=std::max(a.lo,-S); a.hi=std::min(a.hi,S); return a.lo<=a.hi; }
Iv C2=Iv::rat(29241,10000), one=Iv::rat(1), two=Iv::rat(2);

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
int main() {
  // Exact constants A0=10000/19241 and ell=343889/1214100.
  const I64 cmin_num = -20000LL*1214100 + 343889LL*19241;
  const I64 cmin_den = 19241LL*1214100;
  const Iv cmin=Iv::rat(cmin_num,cmin_den), cmax=Iv::rat(-343889,1214100);
  std::cout << "{\"scale\":16777216,\"slabs\":[";
  bool first=true;
  for(int j=0;j<10;j++) {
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
