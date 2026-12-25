// independent: true least total of two triangles with double contact, by direct sampling (no interval code)
#include "geo.h"
int main(int ac,char**av){int job=atoi(av[1]);const char*nm[]={"pseudo_area","pseudo_shared","pseudo_egressive","not_large","dimer_isosceles"};double T=2*ACRIT+(job==0?-EM:job==3?EM:0);mt19937_64 g(5+job);uniform_real_distribution<double>U(0,1);normal_distribution<double>N;
 auto f=[&](double d,double a,double c,int nw)->double{if(d<1.72||d>2.09||(job==1&&d<1.8)||(job==2&&d>1.8)||sepv(a,{d,0},c)<0)return 9;double m1=9,m0=9;
  auto side=[&](double a,double c,auto ok,double&m){for(int l=0;l<nw;l++){double w=P5*l/nw;contacts(d,a,c,w,[&](double x,double y){double p=hypot(x,y),q=hypot(x-d,y);if(ok(x,p,q,w))m=min(m,d*y/2);});}};
  side(a,c,[&](double,double p,double q,double){return p<=d&&q<=d&&(job!=4||max(p,q)>=d-2e-3);},m1);if(m1>ACRIT)return 9;
  double A=c+PI/5,C=a+PI/5;side(A,C,[&](double x,double p,double q,double w){if(x<0||x>d||p*p+q*q<d*d)return false;if(job==4)return p<=d&&q<=d;if(job==3)return(q>=1.8&&sin(5*(w-C))<=0)||(p>=1.8&&sin(5*(A-w))<=0);if(max(p,q)<d)return false;return job!=2||max(p,q)<=1.8;},m0);return m1+m0;};
 double best=9,B[3]={};long feas=0;for(int run=0;run<40;run++){double v[3],cur=9;for(int t=0;t<3000&&cur>=9;t++){v[0]=1.72+.3*U(g);v[1]=U(g)*P5;v[2]=U(g)*P5;cur=f(v[0],v[1],v[2],90);}if(cur>=9)continue;
  for(int it=0;it<700;it++){double s=.06*exp(-it/110.),w[3]={v[0]+s*N(g),v[1]+s*N(g),v[2]+s*N(g)};double e=f(w[0],w[1],w[2],it<350?180:1440);if(e<9)feas++;if(e<cur||it==350){if(it==350)e=f(v[0],v[1],v[2],1440),copy(v,v+3,w);cur=e;copy(w,w+3,v);}}
  if(cur<best){best=cur;copy(v,v+3,B);}}
 printf("%-17s least total found %.4f, bound %.4f, slack %.4f at d %.3f a %.1f c %.1f (feasible points %ld)\n",nm[job],best,T,best-T,B[0],B[1]*57.3,B[2]*57.3,feas);}
