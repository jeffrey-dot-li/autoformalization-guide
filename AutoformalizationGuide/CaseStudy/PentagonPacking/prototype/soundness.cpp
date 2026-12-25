// The bound of box.h against sampled triangles, on boxes of all sizes.   ./soundness SEED
#include "box.h"
#include <ctime>
int main(int ac,char**av){mt19937_64 g(atoi(av[1]));uniform_real_distribution<double>U(0,1);long n=0,bad=0,cmp=0;double worst=0;time_t t0=time(0);
 while(time(0)-t0<25)for(int q=0;q<5;q++){int fl=(int[]){0,LONG,PSE,PSE|SH18,LONG|TIED}[q];double e=pow(10,-2.6*U(g)),d=1.75+.3*U(g),dr=.05*e*U(g),a=P5*U(g),ar=.63*e*U(g),c=P5*U(g),cr_=.63*e*U(g),w=P5*U(g),wr=.63*e*U(g);double v=areaLow(d,dr,a,ar,c,cr_,w,wr,fl);n++;if(v<.9)continue;double m=9;
  for(int z=0;z<60;z++){auto r=[&]{double x=2*U(g)-1;return z%3?x:(x>0?1.:-1.);};double D=d+dr*r();contacts(D,a+ar*r(),c+cr_*r(),w+wr*r(),[&](double x,double y){double p=hypot(x,y),q=hypot(x-D,y);
    if((fl&LONG)&&max(p,q)>D)return;if((fl&SH18)&&max(p,q)>1.8)return;if((fl&(PSE|TIED))&&max(p,q)<D)return;m=min(m,D*y/2);});}
  if(m<9)cmp++;if(m<v-1e-9){bad++;worst=max(worst,v-m);}}
 printf("seed %s: boxes %ld, compared %ld, bound violated %ld, worst %.5f\n",av[1],n,cmp,bad,worst);}
