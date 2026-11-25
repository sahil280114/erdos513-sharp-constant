// Independent integer arithmetic kernel for Section 8.2 angular quadrature.
// Floating point only seeds an integer square root; exact comparisons correct it.
#include <cstdint>
#include <cmath>
#include <limits>
using U = unsigned __int128;
using I = __int128;
static constexpr U F = U(1)<<40;
static U root_floor(U x) {
    uint64_t r=(uint64_t)sqrtl((long double)x);
    while (U(r)*r>x) --r;
    while (U(r+1)*(r+1)<=x) ++r;
    return r;
}
static I floor_shift25(I x) {
    if (x>=0) return x>>25;
    return -((-x+((I(1)<<25)-1))>>25);
}

// coef layout: component, increasing mode, real/imaginary; scale 2^30.
// roots layout: angular node, real/imaginary; scale 2^30.
// Return sum of upward sample norms, in units of 2^-35.
extern "C" int integrate_integer(
    const int64_t* coef, int components, int lo, int hi,
    const int64_t* roots, int grid, int kind,
    int eta_num, int eta_den, int zeta_num, int zeta_den,
    int edges, int middle, uint64_t* result) {
    if(components<1 || components>4 || lo>hi || grid<=hi-lo) return 1;
    const int modes=hi-lo+1;
    U total=0;
    for(int v=0;v<grid;++v) {
        U energies[4]={0,0,0,0}, ratios[4]={0,0,0,0};
        U sum=0;
        for(int j=0;j<components;++j) {
            I real=0,imag=0;
            for(int n=lo;n<=hi;++n) {
                int k=(v*n)%grid; if(k<0)k+=grid;
                int offset=2*(j*modes+n-lo);
                I a=coef[offset],b=coef[offset+1],c=roots[2*k],d=roots[2*k+1];
                real+=a*c-b*d; imag+=a*d+b*c;
            }
            real=floor_shift25(real); imag=floor_shift25(imag);
            if(real<=-(I(1)<<43) || real>=(I(1)<<43) || imag<=-(I(1)<<43) || imag>=(I(1)<<43)) return 2;
            energies[j]=U(real*real+imag*imag); sum+=energies[j];
        }
        if(sum==0) continue;
        if(sum>=(U(1)<<87)) return 3;
        for(int j=0;j<components;++j) ratios[j]=(energies[j]*F)/sum;
        U correction=0;
        if(kind==1 || kind==3) {
            U pairs=0;
            for(int i=0;i<components;++i) for(int j=i+1;j<components;++j)
                if(edges&(1<<(4*i+j))) pairs+=(ratios[i]*ratios[j])/F;
            correction=U(eta_num)*pairs/U(eta_den);
            if(kind==3) correction+=U(zeta_num)*((pairs*pairs)/F)/U(zeta_den);
        } else if(kind==2) {
            if(components!=3 || middle<0 || middle>=3) return 4;
            int a=(middle+1)%3,b=(middle+2)%3;
            U ra=root_floor(energies[a]),rb=root_floor(energies[b]);
            U gap=0;
            if(ra>rb+1) gap=ra-rb-1;
            if(rb>ra+1) gap=rb-ra-1;
            U gapratio=(gap*gap*F)/sum;
            correction=(ratios[a]*ratios[b]/F)/4+(ratios[middle]*gapratio/F)/16;
        }
        if(correction>=F) return 5;
        U upper=root_floor(sum)+1;
        total+=(upper*(F-correction)+F-1)/F;
    }
    if(total>std::numeric_limits<uint64_t>::max())return 6;
    *result=(uint64_t)total;
    return 0;
}
