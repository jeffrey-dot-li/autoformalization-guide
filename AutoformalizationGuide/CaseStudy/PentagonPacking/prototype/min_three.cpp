// Direct minimisation of T0+T1+T2 (outer triangles with exact double contact), without interval code. ./min3 JOB SEED
#include "geo.h"
#include <ctime>
int job;double outer(double d,double a,double c,bool LG,int nw){double m=9;for(int l=0;l<nw;l++)contacts(d,a,c,P5*l/nw,[&](double x,double y){double p=x*x+y*y,q=(d-x)*(d-x)+y*y;if(LG&&(p>d*d||q>d*d))return;m=min(m,d*y/2);});return m;}
// v = d1,d2,alpha, rotations of A,C,D. Returns the total, or 10+violation
double f(const double*v,int nw){double d1=v[0],d2=v[1],al=v[2],A=v[3],C=v[4],D=v[5];double Dx=d2*cos(al)-d1,Dy=d2*sin(al),e2=Dx*Dx+Dy*Dy,e=sqrt(e2),pen=0;auto P=[&](double x){if(x<0)pen-=x;};
 P(d1-1.6);P(PI/2-al);P(d1-d2*cos(al));P(d2-d1*cos(al));P(sepv(A,{d1,0},C));P(sepv(A-al,{d2,0},D-al));P(sepv(C,{Dx,Dy},D));if(job==1){P(d2-1.8);P(d2-d1);P(d2-e);}if(job==2){P(e-1.72);}
 if(pen>0)return 20+pen;double A0=d1*d2*sin(al)/2,m1=outer(d1,-A,-C,true,nw),m2=outer(d2,A-al,D-al,job!=1,nw);if(m1>ACRIT)return 15+min(m1,3.);if(job==1&&A0+m1>2*ACRIT)return 12+A0+m1;if(job!=1&&m2>ACRIT)return 11+min(m2,3.);return (job==2?2./3:1)*A0+m1+m2;}
int main(int ac,char**av){job=atoi(av[1]);mt19937_64 g(atoi(av[2])*77+job);uniform_real_distribution<double>U(0,1);normal_distribution<double>N;double best=99,B[6]={};long feas=0;int hits=0;time_t t0=time(0);
 while(time(0)-t0<50){double v[6]={1.73+.12*U(g),(job==1?1.8:1.73)+.12*U(g),.85+.3*U(g),P5*U(g),P5*U(g),P5*U(g)};double cur=f(v,120),sg=.12;int stall=0;
  for(int it=0;it<2600&&sg>2e-4;it++){double w[6];for(int k=0;k<6;k++)w[k]=v[k]+(U(g)<.5?sg*N(g):0);int nw=sg>.02?120:sg>.004?360:1440;double e=f(w,nw);if(e<9)feas++;if(e<cur){cur=e;copy(w,w+6,v);stall=0;}else if(++stall>60){sg*=.75;stall=0;cur=f(v,sg>.02?120:sg>.004?360:1440);}}
  if(cur<9)hits++;if(cur<best){best=cur;copy(v,v+6,B);}}
 double T=job==2?8./3*ACRIT:3*ACRIT+EM;printf("job %d seed %s: runs ending feasible %d, feasible points %ld, least %.4f, slack %.4f at",job,av[2],hits,feas,best,best-T);for(int k=0;k<6;k++)printf(" %.3f",B[k]);puts("");}
