// The box test for one triangle. The base goes from A = (0,0) to C = (D,0), the outer pentagon B is above it.
// The centre b of B is the crossing of a line for A (normal (cos s, sin s), offset r1 = K + cos e1) and a line
// for C (normal (-cos u, sin u), offset r2 = K + cos e2). The angles s, u, e1, e2 are linear in (a, c, w).
//   sin(s+u) y = cos s (r2 - D cos u) + cos u r1,   sin(s+u) x = r1 sin u - r2 sin s + D cos u sin s.
// Every condition is "a sum of terms c D^k f(p) g(q) is positive", f, g = sin or cos. `Sum` bounds such a sum by
// its value, its linear part and an explicit remainder. Doubles, no outward rounding: this is not a proof.
#pragma once
#include "geo.h"
struct Lf{double v,g[3];};                       // linear form in (a,c,w), value at the centre
struct Ang{double s,c;const double*g;};          // sine and cosine at the centre
struct Sum{const double*r;double d,dr,v=0,g[4]={0,0,0,0},q=0; // r = radii of (a,c,w)
  void add(double c,int k,bool f,const Ang&p,bool h,const Ang&t){ // f,h: true = cos
    double F=f?p.c:p.s,Fd=f?-p.s:p.c,H=h?t.c:t.s,Hd=h?-t.s:t.c,T=F*H,rp=0,rm=0,dk=k==0?1:k==1?d:d*d,l=0;
    for(int i=0;i<3;i++){g[i]+=c*dk*(Fd*H*p.g[i]+F*Hd*t.g[i]);rp+=fabs(p.g[i]+t.g[i])*r[i];rm+=fabs(p.g[i]-t.g[i])*r[i];l+=(fabs(p.g[i])+fabs(t.g[i]))*r[i];}
    v+=c*dk*T;if(k)g[3]+=c*(k==1?1:2*d)*T;
    q+=fabs(c)*(dk*(rp*rp+rm*rm)/4+(k?(k==1?1:2*d)*dr*l:0)+(k==2?dr*dr:0));}
  double lin()const{return fabs(g[0])*r[0]+fabs(g[1])*r[1]+fabs(g[2])*r[2]+fabs(g[3])*dr;}
  double low()const{return v-lin()-q;} double high()const{return v+lin()+q;}};
enum{LONG=1,PSE=2,SH18=4,NL=8,TIED=16};          // side conditions, see conditions()
static long wboxes=0;
const double UNKNOWN=-1;
struct Pr{double d,dr,r[3];Ang s,u,e1,e2,z;double x,y;
  Sum mk()const{return Sum{r,d,dr};}
  void addX(Sum&S,double c)const{S.add(c*K,0,false,u,true,z);S.add(c,0,false,u,true,e1);S.add(-c*K,0,false,s,true,z);S.add(-c,0,false,s,true,e2);S.add(c,1,true,u,false,s);}
  void addY(Sum&S,double c)const{S.add(c*K,0,true,s,true,z);S.add(c,0,true,s,true,e2);S.add(-c,1,true,s,true,u);S.add(c*K,0,true,u,true,z);S.add(c,0,true,u,true,e1);}
  void addN(Sum&S,double c,int k)const{S.add(c,k,false,s,true,u);S.add(c,k,true,s,false,u);}  // c D^k sin(s+u)
  // projection of b (or b-C) to a unit vector (ex,ey), times sin(s+u)
  void proj(Sum&S,bool fromC,double ex,double ey,double c)const{addX(S,c*ex);addY(S,c*ey);if(fromC)addN(S,-c*ex,1);}
  void unit(bool fromC,double&ex,double&ey)const{double X=fromC?x-d:x,n=hypot(X,y);ex=X/n;ey=y/n;}
  // surely |b| > D (or > val if val>0) ; surely |b| < D (or < val)
  bool longer(bool C,double val)const{double ex,ey;unit(C,ex,ey);Sum S=mk();proj(S,C,ex,ey,1);if(val>0)addN(S,-val,0);else addN(S,-1,1);return S.low()>0;}
  bool shorter(bool C,double val,double smin)const{double ex,ey;unit(C,ex,ey);Sum t=mk();proj(t,C,-ey,ex,1);double tb=(fabs(t.v)+t.lin()+t.q)/smin; // |b| <= p + t^2/(2p), p >= 1.2
    Sum p=mk();proj(p,C,ex,ey,1);if(p.low()<1.2)return false;
    Sum S=mk();proj(S,C,ex,ey,-1);if(val>0)addN(S,val,0);else addN(S,1,1);return S.low()>tb*tb/2.4;}
};
// Lower bound for the area of all triangles in the box with the side conditions, at most `cap`.
inline double areaLow(double d,double dr,double a,double ar,double c,double cr_,double w,double wr,int fl){wboxes++;
  double best=min(.79*(d-dr),1.38);            // valid for every pair of lines which is skipped below
 const double R[3]={ar,cr_,wr};static const double Z[3]={0,0,0},E1[3]={-1,0,1},E2[3]={0,-1,1};static const double GA[3]={1,0,0},GW[3]={0,0,1},GC[3]={0,-1,0},GM[3]={0,0,-1};
  double e1=remainder(w-a,P5),e2=remainder(w-c,P5);Ang A1{sin(e1),cos(e1),E1},A2{sin(e2),cos(e2),E2},z{0,1,Z};
  struct L{double v,rad;Ang a;}A[10],C[10];int na=0,nc=0;
  for(int k=0;k<5;k++)for(int t=0;t<4;t++){double v=remainder(t==0?a+P5*k+PI/5:t==1?w+P5*k:t==2?PI-(c+P5*k+PI/5):PI-(w+P5*k),2*PI),r=t==0?ar:t==2?cr_:wr;
    if(v+r<=0||v-r>=PI/2)continue;               // then the area is at least 1.38, or there is no such triangle
    L l{v,r,{sin(v),cos(v),t==0?GA:t==1?GW:t==2?GC:GM}};if(t<2)A[na++]=l;else C[nc++]=l;}
  for(int i=0;i<na;i++)for(int j=0;j<nc;j++){double lo=A[i].v-A[i].rad+C[j].v-C[j].rad,hi=A[i].v+A[i].rad+C[j].v+C[j].rad;
    if(lo>=PI-.07||hi<=.6)continue;               // y >= 1.58 for all points of the box
    double smin=min(sin(max(lo,0.)),sin(min(hi,PI)));if(smin<.05)return UNKNOWN;
    Pr p{d,dr,{ar,cr_,wr},A[i].a,C[j].a,A1,A2,z,0,0};double sn=p.s.s*p.u.c+p.s.c*p.u.s,r1=K+A1.c,r2=K+A2.c;
    p.y=(p.s.c*(r2-d*p.u.c)+p.u.c*r1)/sn;p.x=(r1*p.u.s-r2*p.s.s+d*p.u.c*p.s.s)/sn;
    if(p.y>.5){
      if((fl&LONG)&&(p.longer(0,0)||p.longer(1,0)))continue;
      if((fl&SH18)&&(p.longer(0,1.8)||p.longer(1,1.8)))continue;
      if((fl&(PSE|TIED))&&p.shorter(0,0,smin)&&p.shorter(1,0,smin))continue;
      if(fl&NL){auto large=[&](double f,double r){return f-r>0&&f+r<PI/5;};
        if((large(e2,wr+cr_)||p.shorter(1,1.8,smin))&&(large(-e1,wr+ar)||p.shorter(0,1.8,smin)))continue;}
      Sum S=p.mk();p.addX(S,-1);if(S.low()>0)continue;Sum Q=p.mk();p.addX(Q,1);p.addN(Q,-1,1);if(Q.low()>0)continue;} // 0 <= x <= D
    double A0=d*p.y/2;Sum G=p.mk();              // D (sin(s+u) y) - 2 A0 sin(s+u)
    G.add(K,1,true,p.s,true,z);G.add(1,1,true,p.s,true,A2);G.add(-1,2,true,p.s,true,p.u);G.add(K,1,true,p.u,true,z);G.add(1,1,true,p.u,true,A1);p.addN(G,-2*A0,0);
    best=min(best,A0-(G.lin()+G.q)/(2*smin));}
  return best;}
