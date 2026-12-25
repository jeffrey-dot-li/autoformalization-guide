// Close to the ice-ray: C = 1 + g + e^{i delta}(K + i t), B = b with rotation -e^{i omega}, A = 0.
// Least ratio (area - gammaAreaB(t) + 4/25 delta) / (|delta|+|omega|+g) over a grid, and what happens for |omega| > 0.1.
#include "geo.h"
int main(){double lr=9,far=9,big=0;long n=0;const double M=.05;const int N=20;
 #pragma omp parallel for reduction(min:lr,far) reduction(max:big) reduction(+:n) schedule(dynamic)
 for(int i=-N;i<=N;i++)for(int j=-N;j<=N;j++)for(int h=0;h<=10;h++){double t=M*i/N,de=M*j/N,g=M*h/10;V c{1+g+K*cos(de)-t*sin(de),K*sin(de)+t*cos(de)};double d=hypot(c.x,c.y),f=atan2(c.y,c.x),gA=((1+K)*(3*K*S+K*t)-t*(2*K*K-S*S-S*t))/2;
  double ax=1+K,by=3*K*S+K*t,bx=2*K*K-S*S-S*t;
  for(int l=-360;l<360;l++){double om=PI/5*l/360;V gb{bx*cos(f)+by*sin(f),-bx*sin(f)+by*cos(f)};(void)ax;
   contacts(d,-f,de-f,PI+om-f,[&](double x,double y){if(hypot(x,y)>d+1e-9||hypot(x-d,y)>d+1e-9)return;double ar=d*y/2,s=fabs(de)+fabs(om)+g;n++;double dist=hypot(x-gb.x,y-gb.y);
    if(fabs(om)<=.1){if(s>1e-9)lr=min(lr,(ar-gA+.16*de)/s);big=max(big,ar<1.31?dist:0.);}else far=min(far,ar-gA+.16*de);});}}
 printf("points %ld; |omega|<=0.1: least ratio %.4f, largest |b-gammaB| with area<1.31: %.3f; |omega|>0.1: least excess %.4f\n",n,lr,big,far);}
