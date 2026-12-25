// Three triangles: T0 = (A,C,D) with a triangle attached to AC and one to AD. Search over pairs of states (d,a,c).
//   ./hinge JOB PART PARTS [SHIFT]      JOB 0 pent3, 1 pseudo_area3, 2 the hinge which gives pent4
// First a search with look-ahead finds the certificate. Then we count the boxes that prove the bounds it uses.
#include "box.h"
#include <unordered_map>
#include <cstdint>
struct Cell{int ld,la,lc;long i,j,k;};struct Bx{double d,dr,a,ar,c,cr;};const double D0=1.72,DW=.38;
Bx bx(const Cell&u){double hd=DW/(1<<u.ld),ha=P5/(1<<u.la),hc=P5/(1<<u.lc);return{D0+hd*(u.i+.5),hd/2,ha*(u.j+.5),ha/2,hc*(u.k+.5),hc/2};}
uint64_t key(const Cell&u,int fl){return (uint64_t)(fl!=0)<<63^((((uint64_t)u.ld<<4|u.la)<<4|u.lc)<<48)^((uint64_t)u.i<<32)^((uint64_t)u.j<<16)^u.k;}
int job;double lam,T,emin2;long pairs,fail;int ML=8,MX=11;const int G=5;double AM=ACRIT+2*EM; // T2 <= a_crit + 2 eps_M by pseudo_area
bool overlapAC(const Bx&b){return sepv(b.a,{b.d,0},b.c)+b.dr+(b.ar+b.cr)*1.1<0;}
double ws(const Bx&b,double w,double wr,double wmin,double cut,int fl){double v=areaLow(b.d,b.dr,b.a,b.ar,b.c,b.cr,w,wr,fl);if(v>=cut||wr<=wmin)return v;double x=ws(b,w-wr/2,wr/2,wmin,cut,fl);return min(x,ws(b,w+wr/2,wr/2,wmin,min(cut,x),fl));}
unordered_map<uint64_t,float> hm;
double H(const Cell&u,int fl){auto k=key(u,fl);auto it=hm.find(k);if(it!=hm.end())return it->second;double v;int m=max({u.la,u.lc,u.ld+1,G});
 if(u.la<m||u.lc<m||u.ld<m-2){Cell x=u,y=u;if(u.lc<m){x.lc++;y.lc++;x.k=2*u.k;y.k=x.k+1;}else if(u.la<m){x.la++;y.la++;x.j=2*u.j;y.j=x.j+1;}else{x.ld++;y.ld++;x.i=2*u.i;y.i=x.i+1;}v=min(H(x,fl),H(y,fl));}
 else{Bx b=bx(u);v=overlapAC(b)?9:ws(b,P5/2,P5/2,max({b.ar,b.cr,b.dr/2})*.5,AM+1e-6,fl)-1e-6;}
 hm[k]=v;return v;}
int f2(){return job==1?0:LONG;}double lim2(){return job==1?AM:ACRIT;}
// 1: excluded by the shape of T0 or an overlap of C and D; otherwise A = least area of T0
bool shape(const Cell&u,const Cell&v,int kk,double&A,double&s){Bx p=bx(u),q=bx(v);double a1=p.d-p.dr,b1=p.d+p.dr,a2=q.d-q.dr,b2=q.d+q.dr;if(job==1&&(b2<=1.8||b2<a1))return 1;
 double al=P5*kk-(p.a+q.a),ar=p.ar+q.ar,lo=al-ar,hi=al+ar;if(hi<.75||lo>PI/2)return 1;lo=max(lo,0.);hi=min(hi,PI/2);double cl=cos(hi),ch=cos(lo),M=0,m=9;for(double x:{a1,b1})for(double y:{a2,b2}){M=max(M,x*x+y*y-2*x*y*cl);m=min(m,x*x+y*y-2*x*y*ch);}
 if(M<emin2||b1<a2*cl||b2<a1*cl||(job==1&&b2*b2<m))return 1;s=sepv(-p.c,{q.d*cos(al)-p.d,q.d*sin(al)},q.c+al)+p.dr+q.dr+b2*ar+p.cr+q.cr+ar;if(s<0)return 1;A=a1*a2/2*sin(lo);return 0;}
double pot(const Cell&u,const Cell&v,int kk){double A,s;if(shape(u,v,kk,A,s))return 0;double m1=max(1.237,H(u,LONG)),m2=max(1.237,H(v,f2()));if(m1>ACRIT||m2>lim2()||(job==1&&A+m1>2*ACRIT))return 0;double n=T-lam*A-m1-m2;return n<0?0:min(n,.35*s)+.002;}
struct Rq{Cell c;int fl;double r;};unordered_map<uint64_t,Rq> rq;long useA,useO;
void need(const Cell&u,int fl,double r){if(r<=1.237)return;auto&x=rq[key(u,fl)];if(r>x.r)x={u,fl,r};}
void leaf(const Cell&u,const Cell&v,int kk){double A,s;if(shape(u,v,kk,A,s)){useO++;return;}useA++;double m1=max(1.237,H(u,LONG)),m2=max(1.237,H(v,f2())),n=lam*A+m1+m2-T;
 if(n>=0){double x=n/2,y=n/2;if(m1-x<1.237){x=m1-1.237;y=n-x;}else if(m2-y<1.237){y=m2-1.237;x=n-y;}if(m1-x>ACRIT)need(u,LONG,ACRIT);else if(m2-y>lim2())need(v,f2(),lim2());else{need(u,LONG,m1-x);need(v,f2(),m2-y);}}
 else if(m1>ACRIT)need(u,LONG,ACRIT);else if(m2>lim2())need(v,f2(),lim2());else need(u,LONG,2*ACRIT-A);}
void split(const Cell&u,const Cell&v,int b,int s,Cell&x,Cell&y){x=u;y=v;Cell&z=b<3?x:y;if(b%3==0){z.ld++;z.i=2*z.i+s;}else if(b%3==1){z.la++;z.j=2*z.j+s;}else{z.lc++;z.k=2*z.k+s;}}
void rec(const Cell&u,const Cell&v,int kk,double P){if(fail>2000)return;if(P<=0){pairs++;leaf(u,v,kk);return;}int L[6]={u.ld+1,u.la,u.lc,v.ld+1,v.la,v.lc},bb=-1;double bs=1e9,bp[2]={};Cell x,y;
 for(int b=0;b<6;b++){if(L[b]>=ML)continue;split(u,v,b,0,x,y);double p0=pot(x,y,kk);split(u,v,b,1,x,y);double p1=pot(x,y,kk),sc=(pow(p0,2.5)+pow(p1,2.5))*(1+.0001*L[b]);if(sc<bs){bs=sc;bb=b;bp[0]=p0;bp[1]=p1;}}
 if(bb<0){if(ML<MX){ML++;rec(u,v,kk,P);ML--;}else fail++;return;}pairs++;for(int s=0;s<2;s++){split(u,v,bb,s,x,y);rec(x,y,kk,bp[s]);}}
long pf;void prove(Bx b,double w,double wr,int fl,double r,int dep){if(overlapAC(b)){wboxes++;return;}if(areaLow(b.d,b.dr,b.a,b.ar,b.c,b.cr,w,wr,fl)>=r)return;if(dep>45){pf++;return;}double m=max({b.dr*.7,b.ar,b.cr,wr*1.0001});
 for(int s=-1;s<2;s+=2){Bx x=b;double W=w,R=wr;if(m==wr*1.0001){W+=s*wr/2;R/=2;}else if(m==b.ar){x.a+=s*b.ar/2;x.ar/=2;}else if(m==b.cr){x.c+=s*b.cr/2;x.cr/=2;}else{x.d+=s*b.dr/2;x.dr/=2;}prove(x,W,R,fl,r,dep+1);}}
int main(int ac,char**av){job=atoi(av[1]);int part=atoi(av[2]),np=atoi(av[3]);lam=job==2?2./3:1;T=(job==2?8./3*ACRIT:3*ACRIT+EM)+(ac>4?atof(av[4]):0);if(ac>4)AM+=atof(av[4]);emin2=job==2?1.72*1.72:4*K*K;int id=0;
 for(int kk=1;kk<=2;kk++)for(int i=0;i<16;i++)for(int j=job==1?0:i;j<16;j++){if(id++%np!=part)continue;Cell r{0,4,0,0,i,0},q{0,4,0,0,j,0};rec(r,q,kk,pot(r,q,kk));}
 long s=wboxes;wboxes=0;if(!fail)for(auto&e:rq)prove(bx(e.second.c),P5/2,P5/2,e.second.fl,e.second.r-1e-6,0);
 printf("%d %d %ld %ld %zu %ld %ld %ld %ld %ld\n",job,part,pairs,fail,rq.size(),wboxes,pf,useA,useO,s);}
