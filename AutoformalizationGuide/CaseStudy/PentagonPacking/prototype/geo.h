#pragma once
#include <cmath>
#include <vector>
#include <cstdio>
#include <algorithm>
#include <random>
using namespace std;
const double PI=M_PI,K=cos(PI/5),S=sin(PI/5),P5=2*PI/5,ACRIT=1.5*S*K*(1+K),EM=.008;
struct V{double x,y;};
inline double cr(V a,V b){return a.x*b.y-a.y*b.x;}
// support of pentagon with vertex directions r+2pi k/5
inline double sup(double r,double t){double u=remainder(t-r,P5);return cos(u);}
// A at 0 rot a, B at p rot b nonoverlapping up to eps
inline double sepv(double a,V p,double b){double m=-9;for(int k=0;k<5;k++){
  double t=a+P5*k+PI/5;m=max(m,p.x*cos(t)+p.y*sin(t)-K-sup(b,t+PI));
  t=b+P5*k; /* outward normals of B: b+pi/5+.. ; facing A => n=-that */
  m=max(m,p.x*cos(t)+p.y*sin(t)-K-sup(a,t));}return m;}
// lines (normal angle t, offset r) of the decagon K = A - B
struct Ln{double c,s,r;};
inline void lines(double a,double b,Ln*L){for(int k=0;k<5;k++){double t=a+P5*k+PI/5;L[k]={cos(t),sin(t),K+sup(b,t+PI)};
  t=b+P5*k;L[5+k]={cos(t),sin(t),K+sup(a,t)};}}
inline double val(const Ln*L,double x,double y){double m=-9;for(int i=0;i<10;i++)m=max(m,L[i].c*x+L[i].s*y-L[i].r);return m;}
// all double contacts of B above edge A(0,0)-C(d,0); f(x,y)
template<class Fn>inline void contacts(double d,double a,double c,double w,Fn f){Ln A[10],C[10];lines(a,w,A);lines(c,w,C);
  for(int i=0;i<10;i++){if(A[i].c*.9+A[i].s*1.5<1.0)continue;for(int j=0;j<10;j++){if(-C[j].c*.9+C[j].s*1.5<1.0)continue;
    double D=A[i].c*C[j].s-A[i].s*C[j].c;if(fabs(D)<1e-9)continue;double r2=C[j].r+C[j].c*d;
    double x=(A[i].r*C[j].s-A[i].s*r2)/D,y=(A[i].c*r2-A[i].r*C[j].c)/D;if(y<1||y>2.2||x<0||x>d)continue;
    if(fabs(val(A,x,y))<1e-9&&fabs(val(C,x-d,y))<1e-9)f(x,y);}}}
