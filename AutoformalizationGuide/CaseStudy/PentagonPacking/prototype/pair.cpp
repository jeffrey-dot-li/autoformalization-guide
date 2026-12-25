// Two triangles with a common edge. Search over its state (d,a,c); each side has its own search in w.
//   ./pair JOB [SHIFT]     SHIFT is added to the bound (positive control: the search must fail above the minimum)
#include "box.h"
long boxes,fails;int F1,F0;bool excl;double T;
double side(double d,double dr,double a,double ar,double c,double cr_,double w,double wr,int fl,double wmin,double cut){double v=areaLow(d,dr,a,ar,c,cr_,w,wr,fl);if(v>=cut||wr<=wmin)return v;
 double x=side(d,dr,a,ar,c,cr_,w-wr/2,wr/2,fl,wmin,cut);return x<1?x:min(x,side(d,dr,a,ar,c,cr_,w+wr/2,wr/2,fl,wmin,cut));}
// The whole box is in the neighbourhood of the ice-ray of `IsNearIceRay`: |t|, |delta| <= 1/20 and g <= 1/20.
// p is the rotation of the pointing pentagon relative to the edge, q that of the other one:
//   d e^{-ip} = 1 + g + e^{i delta} (K + i t), delta = q - p.  All partial derivatives are at most 2.
bool near(double d,double dr,double p,double pr,double q,double qr){double de=q-p,t=(-d*sin(p)-K*sin(de))/cos(de),g=d*cos(p)-1-K*cos(de)+t*sin(de),e=.1*dr+2*pr+qr;
 return fabs(de)<.2&&fabs(de)+pr+qr<=.05&&fabs(t)+e<=.05&&g+dr+.2*(pr+qr)<=.05;}
void rec(double d,double dr,double a,double ar,double c,double cr_,int dep){if(fails>50)return;boxes++;if(sepv(a,{d,0},c)+dr+(ar+cr_)*1.1<0)return; // A and C overlap
 if(excl)for(int z=0;z<2;z++)if(near(d,dr,remainder((z?c:a)+z*PI/5,P5),z?cr_:ar,remainder((z?a:c)+z*PI/5,P5),z?ar:cr_))return; // close to the ice-ray
 double wm=max({ar,cr_,dr/2})*.5;if(max(ar,cr_)<.08){double m1=max(1.237,side(d,dr,a,ar,c,cr_,P5/2,P5/2,F1,wm,T-1.237+1e-9));if(m1>ACRIT)return;double m0=side(d,dr,c+PI/5,cr_,a+PI/5,ar,P5/2,P5/2,F0,wm,T-m1+1e-9);if(m1+m0>T)return;}
 if(dep>42){fails++;return;}
 if(dr>max(ar,cr_)*1.2){rec(d-dr/2,dr/2,a,ar,c,cr_,dep+1);rec(d+dr/2,dr/2,a,ar,c,cr_,dep+1);}else if(ar>=cr_){rec(d,dr,a-ar/2,ar/2,c,cr_,dep+1);rec(d,dr,a+ar/2,ar/2,c,cr_,dep+1);}else{rec(d,dr,a,ar,c-cr_/2,cr_/2,dep+1);rec(d,dr,a,ar,c+cr_/2,cr_/2,dep+1);}}
int main(int ac,char**av){int job=atoi(av[1]);double sh=ac>2?atof(av[2]):0,lo=1.72,hi=2.10;const char*nm[]={"pseudo_area","pseudo_shared","pseudo_egressive","not_large","dimer_isosceles","dimer away from ice-ray"};
 F1=LONG;F0=PSE;T=2*ACRIT;if(job==0)T-=EM;if(job==1)lo=1.8;if(job==2){F0=PSE|SH18;hi=1.8;}if(job==3){T+=EM;F0=NL;}if(job==4){F1=LONG|TIED;F0=LONG;}if(job==5){F0=LONG;excl=true;}T+=sh;
 rec((lo+hi)/2,(hi-lo)/2,P5/2,P5/2,P5/2,P5/2,0);printf("%-24s shift %+.4f: shared boxes %ld, one-triangle boxes %ld, %s\n",nm[job],sh,boxes,wboxes,fails?"FAILS":"closes");}
