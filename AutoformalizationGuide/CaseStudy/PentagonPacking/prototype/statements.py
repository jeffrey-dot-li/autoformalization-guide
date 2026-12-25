# Literal check of the statements in OuterTriangle.lean on random data.
import math,random
from math import sin,cos,pi
K=cos(pi/5);random.seed(4)
sup=lambda t:max(cos(t+2*pi*m/5) for m in range(5))
ang=lambda own,k,a,w:(a+2*pi*k/5+pi/5) if own else w+2*pi*k/5
def val(a,p,w): # greatest signed distance of the pentagon with centre p, rotation w from the one at 0
    return max((p[0]*cos(t)+p[1]*sin(t)-K-sup(w-a),t) for o in(0,1) for k in range(5) for t in[ang(o,k,a,w)])
n=par=na=0;bad=[0]*6
while n<40000:
    d=random.uniform(1.72,2.1);a,c,w=[random.uniform(0,2*pi/5) for _ in range(3)]
    if val(a,(d,0),c)[0]<0: continue
    o,o2,k,k2=random.random()<.5,random.random()<.5,random.randrange(5),random.randrange(5)
    s=ang(o,k,a,w);u=pi-ang(o2,k2,c,w);r1=K+sup(w-a);r2=K+sup(w-c);m=sin(s+u)
    if abs(m)<1e-3: continue
    Y=(cos(s)*(r2-d*cos(u))+cos(u)*r1)/m;X=(r1*sin(u)-r2*sin(s)+d*cos(u)*sin(s))/m
    bad[0]+=abs(cos(s)*X+sin(s)*Y-r1)>1e-6 or abs(cos(u)*(d-X)+sin(u)*Y-r2)>1e-6
    if Y<=0 or X<0 or X>d or abs(val(a,(X,Y),w)[0])>1e-7 or abs(val(c,(X-d,Y),w)[0])>1e-7: continue
    n+=1;ar=d*Y/2
    if min(sin(s),cos(s),sin(u),cos(u))<=0: na+=1;bad[1]+=ar<1.38
    else:
        S=s%(2*pi);U=u%(2*pi)
        if S+U<=.6 or S+U>=pi-.07: par+=1;bad[2]+=ar<.79*d
# Term.abs_sub_le
for _ in range(40000):
    k=random.randrange(3);C,p,q=random.uniform(-2,2),random.uniform(-4,4),random.uniform(-4,4);P=[random.choice((-1,0,1)) for _ in'abc'];Q=[random.choice((-1,0,1)) for _ in'abc'];d=random.uniform(0,2.1);de=random.uniform(0,.3);r=[random.uniform(0,.5) for _ in'abc']
    D=d+random.choice((-1,1,random.uniform(-1,1)))*de;h=[x*random.choice((-1,1,random.uniform(-1,1))) for x in r]
    pw=lambda x,e:x**e if e>=0 else 1.0
    ev=C*D**k*cos(p+sum(x*y for x,y in zip(P,h)))*cos(q+sum(x*y for x,y in zip(Q,h)))
    lin=C*d**k*cos(p)*cos(q)+C*k*pw(d,max(k-1,0))*cos(p)*cos(q)*(D-d)-sum(C*d**k*(sin(p)*cos(q)*P[i]+cos(p)*sin(q)*Q[i])*h[i] for i in range(3))
    a1=sum(abs(P[i]+Q[i])*r[i] for i in range(3));a2=sum(abs(P[i]-Q[i])*r[i] for i in range(3));l=sum((abs(P[i])+abs(Q[i]))*r[i] for i in range(3))
    rem=abs(C)*(d**k*(a1*a1+a2*a2)/4+k*pw(d,max(k-1,0))*de*l+(de*de if k==2 else 0))
    bad[3]+=abs(ev-lin)>rem+1e-12
print('contacts',n,'not acute',na,'parallel',par,'violations: crossing %d, not acute %d, parallel %d, Term %d'%tuple(bad[:4]))
