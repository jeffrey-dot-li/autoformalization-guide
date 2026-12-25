# area_ge_of_parallel: sample s,u directly and choose rotations which give these angles.
exec(open('statements.py').read().split('n=par=na=0')[0]); random.seed(9)
n=bad=0;least=9;lown=0
for _ in range(400000):
    d=random.choice((1.72,2.1,random.uniform(1.72,2.1)))
    if random.random()<.7: tot=random.uniform(pi-.07,pi);s=random.uniform(tot-pi/2,pi/2);u=tot-s
    else: tot=random.uniform(.05,.6);s=random.uniform(0,tot);u=tot-s
    o,o2,k,k2=random.random()<.5,random.random()<.5,random.randrange(5),random.randrange(5);t=pi-u
    if not o and not o2:
        # both lines along edges of B: angles differ by a multiple of 72 degrees, impossible here
        continue
    if o: a=s-2*pi*k/5-pi/5;w=random.uniform(0,2*pi/5) if o2 else t-2*pi*k2/5
    else: w=s-2*pi*k/5;a=random.uniform(0,2*pi/5)
    c=t-2*pi*k2/5-pi/5 if o2 else random.uniform(0,2*pi/5)
    r1=K+sup(w-a);r2=K+sup(w-c);m=sin(s+u);Y=(cos(s)*(r2-d*cos(u))+cos(u)*r1)/m;X=(r1*sin(u)-r2*sin(s)+d*cos(u)*sin(s))/m
    # the inequality itself, for every crossing with 0<=X<=d, Y>0 (contact is not needed)
    if not(0<=X<=d and Y>0): continue
    n+=1;lown+=tot<=.6;least=min(least,Y/2-.79);bad+=Y/2<.79
print('nearly parallel crossings with 0<=x<=d: %d (small angle sum: %d), violations %d, least y/2-0.79 = %.5f'%(n,lown,bad,least))
