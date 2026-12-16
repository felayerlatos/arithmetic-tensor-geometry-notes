"""Matched alphabets, true inputs and selectors; only two PAIR wires change.
Display a chess query as four nonnegative local integers (X Y A C).
No KQK tablebases. Requires Python 3.13 with asserts on, no modules from pip.
"""
from pathlib import Path
import argparse,json,sys,math,random
sys.path.insert(0,str(Path(__file__).resolve().parent))
import selector,compass
if not __debug__:raise RuntimeError("Use Python without -O")

def costs(d=7,m=1):
    if d<7 or m<1:raise ValueError("d>=7 and m>=1")
    H=selector.law(d)[0]**m;P=(2*d*d)**m
    S=(2*P+9)*H**2+36
    D=(4*d**4)**m;N=(8*d**8)**m
    U=(24*N+73+12)//13
    b=math.log2(d);a=math.sqrt(5)
    wu=m*((6*b+1)+2*b*a+3+a)
    ws=wu+2*m*b
    assert S<U and D==P*P and N==P**4//(2**m)
    return dict(d=d,m=m,alphabet=D,true=N,per_label=N//D,inputs=D**4,
                plain_minimum_at_least=U,selected_upper=S,block=H,tail=P,
                plain_price=wu,selected_price=ws,clock_price_gap_at_least=2*m*b-
                    3*math.log2(1+math.exp2(-wu/3)))
def decode(d,m,arm):
    P=(2*d*d)**m;D=d**m
    if not 0<=arm<P:raise ValueError("arm")
    t,s=divmod(arm,D*D)
    return t,s//D,s%D
def encode(d,m,t,a,b):
    B=d**m
    if not (0<=t<2**m and 0<=a<B and 0<=b<B):raise ValueError('digit')
    return (t*B+a)*B+b
def place(d,m,X,Y,A,C):
    s=costs(d,m)
    if not all(0<=i<s["alphabet"] for i in (X,Y,A,C)):raise ValueError("four local inputs out of range")
    H,P=s["block"],s["tail"]
    T=H**2-1
    def code(h,idx):
        k,l=divmod(idx,P)
        return selector.vertex(d,m,h,*decode(d,m,k))+H*selector.vertex(d,m,h,*decode(d,m,l))
    u=code(0,X);v=code(1,Y)
    w=selector.vertex(d,m,2,*decode(d,m,A//P))
    z=H*selector.vertex(d,m,2,*decode(d,m,C//P))
    l,r=(A%P)*H**2,(C%P)*H**2
    x=4+2*(T//8)-2*u;y=22+4*(T//8)+4*T+2*v
    a=9+2*(T//8)+4*T+2*w+2*l;c=26+4*(T//8)+8*T-2*z+2*r
    def matches(x,y,a):
        i,b,cp=decode(d,m,x);j,f,bp=decode(d,m,y);k,c,fp=decode(d,m,a)
        return i==j==k and b==bp and f==fp and c==cp
    checks=(matches(X//P,Y//P,A//P),matches(X%P,Y%P,C//P),A%P==C%P)
    n=s["selected_upper"]
    turns,best=compass.solve(n,(x+2,y),(a,c),(x,y))
    assert all(checks)==(u+v+w+z+l-r==0)==(turns%2==1)
    assert -T<=u and 8*u<=T and 0<=v<=T and abs(w)<=T and abs(z)<=T
    assert a-x>=5 and c-y>=4 and turns==2*x+2-int(all(checks))
    return dict(local=(X,Y,A,C),checks=checks,side=n,B=(x,y),W=(x+2,y),Q=(a,c),
        mate=turns,optimal_destination=best[1],check_to=(x,c),check_slow=all(checks))
def pack(d,m,t,a,b,c):
    return encode(d,m,t,a,c),encode(d,m,t,b,a),encode(d,m,t,c,b)
def hit(d,m,tr1,tr2,tail):
    x,y,a=pack(d,m,*tr1)
    i,j,c=pack(d,m,*tr2)
    P=(2*d*d)**m
    return P*x+i,P*y+j,P*a+tail,P*c+tail
def check():
    rng=random.Random(224)
    for d,m in ((7,1),(8,1),(7,2),(32,5),(128,12)):
        g=costs(d,m)
        def test():return (rng.randrange(2**m),)+tuple(rng.randrange(d**m)for _ in range(3))
        for _ in range(7):
            t=hit(d,m,test(),test(),rng.randrange(g['tail']))
            assert place(d,m,*t)['check_slow']
            for j in range(4):
                variant=list(t)
                variant[j]=(variant[j]+rng.randrange(1,g['alphabet']))%g['alphabet']
                assert not place(d,m,*variant)['check_slow']
        print('Pool',d,m,'labels',g['alphabet'],'S upper',g['selected_upper'],'U lower',g['plain_minimum_at_least'])
    print('Pool: matched alphabets and local chess examples OK')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('d',nargs='?',type=int,default=7);p.add_argument('m',nargs='?',type=int,default=1)
    p.add_argument('xyac',nargs='*',type=int,help='zero-based codes X Y A C')
    p.add_argument('--check',action='store_true')
    f=p.parse_args()
    if f.check:check()
    else:
        if f.xyac and len(f.xyac)!=4:p.error('give all four inputs X Y A C')
        print(json.dumps(costs(f.d,f.m),indent=2))
        print(json.dumps(place(f.d,f.m,*(f.xyac or (0,0,0,0))),indent=2))
