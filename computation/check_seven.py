"""Certified full-axis comparison for one heavy leaf among seven (standard Python)."""
from functools import cache
from itertools import product
from fractions import Fraction

N=7
B=10**34

class I:
    """Closed interval with integer endpoints in units of 1/B."""
    __slots__=('l','u')
    def __init__(self,l,u): self.l,self.u=l,u
    def __add__(self,t):return I(self.l+t.l,self.u+t.u)
    def __sub__(self,t):return I(self.l-t.u,self.u-t.l)
    def __mul__(self,t):
        p=(self.l*t.l,self.l*t.u,self.u*t.l,self.u*t.u)
        return I(min(p)//B,-(-max(p)//B))
    def times(self,k):
        return I(self.l*k,self.u*k) if k>=0 else I(self.u*k,self.l*k)
    def inv(self):
        assert self.l>0
        return I(B*B//self.u,-(-B*B//self.l))
    def __repr__(self):return f'[{self.l},{self.u}]/10^34'

def num(k):return I(k*B,k*B)
zero=num(0)
def rat(q):
    p,d=q.as_integer_ratio()
    return I(p*B//d,-(-p*B//d))

@cache
def log_ratio(p,q):
    """ln(p/q) for 1<=p/q<=2, evaluated by positive arctanh series."""
    assert q<=p<=2*q
    z=rat(Fraction(p-q,p+q)); z2=z*z; power=z; acc=zero
    for k in range(40):
        d=2*k+1
        acc+=I(power.l*2//d,-(-power.u*2//d))
        power=power*z2
    # Remainder <= 2 z^81/(81(1-z²)) <= 9 z^81/(4*81).
    return I(acc.l,acc.u-(-9*power.u//324))

@cache
def ln(x):
    p,q=x.as_integer_ratio()
    assert p>=q
    k=p.bit_length()-q.bit_length()
    if (q<<k)>p:k-=1
    return log_ratio(2,1).times(k)+log_ratio(p,q<<k)

@cache
def iparts(m,cap):
    if m==0:return ((),)
    return tuple((a,)+rest for a in range(1,min(m,cap)+1) for rest in iparts(m-a,a))

@cache
def trees(n,mark):
    if n==1:return ('W' if mark else '1',)
    out=set()
    for h in range(1,n) if mark else (0,):
        for p in iparts(n-h,n-h):
            if len(p)+bool(h)<2:continue
            pools=([trees(h,True)] if h else [])+[trees(x,False) for x in p]
            for children in product(*pools):
                out.add(tuple(sorted(children,key=repr)))
    return tuple(out)

def broom(k):
    t=tuple(sorted(['1']*(k-1)+['W'],key=repr))
    for _ in range(N-k):
        t=tuple(sorted(['1',t],key=repr))
    return t

def unmark(t):
    if isinstance(t,str): return '1'
    return tuple(sorted((unmark(c) for c in t),key=repr))

def size(t):
    if isinstance(t,str):return 1,t=='W'
    sz=[size(c) for c in t]
    return sum(x for x,_ in sz),any(a for _,a in sz)

@cache
def data(t):
    # A=c+sum_j g_j (h(W+j)-h(W+j-1)); B=ell W+b.
    if isinstance(t,str):return (0,0,zero,(zero,)*(N-1))
    counts=[size(c) for c in t]; sub=[data(c) for c in t]
    m=sum(x for x,_ in counts); marked=any(a for _,a in counts)
    ell=sum(v[0] for v in sub)+int(marked)
    b=sum(v[1] for v in sub)+m-int(marked)
    c=sum((v[2] for v in sub),start=zero)
    gam=[sum((v[3][j] for v in sub),start=zero) for j in range(N-1)]
    inv=ln(len(t)).inv()
    off=sum((ln(x).times(x) for x,yes in counts if not yes),start=zero)
    if marked:
        h=next(x for x,yes in counts if yes)
        for j in range(h-1,m-1):gam[j]+=inv
        c-=off*inv
    else:c+=(ln(m).times(m)-off)*inv
    return ell,b,c,tuple(gam)

@cache
def phi(x):
    # All functions and their derivatives are respectively increasing/decreasing.
    h=[ln(x+j)*rat(x+j) for j in range(N)]
    return (tuple(h[j+1]-h[j] for j in range(N-1)),
            tuple(ln(x+j+1)-ln(x+j) for j in range(N-1)))

def sumprod(u,v):
    return sum((a*b for a,b in zip(u,v)),start=zero)

@cache
def point(t,x):
    e,b,c,g=data(t); p,d=phi(x)
    return c+sumprod(g,p),sumprod(g,d),rat(x).times(e)+num(b)

@cache
def diff_bounds(t,s,left,right):
    # Difference of cross products and its first derivative.
    # A_t increasing, A'_t decreasing, B_t increasing.
    atL,dtL,btL=point(t,left); atR,dtR,btR=point(t,right)
    asL,dsL,bsL=point(s,left); asR,dsR,bsR=point(s,right)
    DT=I(dtR.l,dtL.u); DS=I(dsR.l,dsL.u)
    AT=I(atL.l,atR.u); AS=I(asL.l,asR.u)
    BT=I(btL.l,btR.u); BS=I(bsL.l,bsR.u)
    dl=atL*bsL-asL*btL
    dr=atR*bsR-asR*btR
    deriv=DT*BS+AT.times(data(s)[0])-DS*BT-AS.times(data(t)[0])
    half=rat((right-left)/2)
    # Each half can be bounded from the closer exterior endpoint.
    lower=min(dl.l+(I(min(0,deriv.l),0)*half).l,
              dr.l-(I(0,max(0,deriv.u))*half).u)
    return lower,dl,dr,deriv

def certify_positive(t,bases,l,h,stats,depth=0):
    stats[0]+=1
    stats[1]=max(stats[1],depth)
    if any(diff_bounds(t,s,l,h)[0]>0 for s in bases):return
    assert depth<30,(t,bases,l,h)
    mid=(l+h)/2
    certify_positive(t,bases,l,mid,stats,depth+1)
    certify_positive(t,bases,mid,h,stats,depth+1)

def decreasing(t,s,l,h):
    *_,deriv=diff_bounds(t,s,l,h)
    if deriv.u<0:return
    assert h-l>Fraction(1,100000),(l,h,deriv)
    m=(l+h)/2
    decreasing(t,s,l,m);decreasing(t,s,m,h)

def tail(t,K):
    e,b,c,g=data(t); L=sum(g,start=zero)
    l2=ln(2).inv()
    # WJ_caterpillar <= ((ln W+1)+(N-1)/W)/ln 2.
    # Use b/W <= b/K on the rival denominator and W>=K in ln W+1.
    denom=num(e)+num(b)*rat(1/K)
    f=L-denom*l2
    rest=c-denom*l2*rat((N-1)/K)
    return f.l>0 and (f*(ln(K)+num(1))+rest).l>0

def run():
    T=trees(N,True); assert len(T)==307
    b2,b3,b4=[broom(k) for k in (2,3,4)]
    # W=1 collapses placements; for W>1 the exchange theorem also establishes
    # strict domination of shallower placements in each unweighted broom.
    canonical={unmark(broom(k)):broom(k) for k in range(2,N+1)}
    representatives=[t for t in T if canonical.get(unmark(t),t)==t]
    K=Fraction(1024); stats=[0,0]
    sections=[(Fraction(1),Fraction(2),[b3,b4]),(Fraction(2),Fraction(5),[b2,b3]),
              (Fraction(5),K,[b2])]
    for l,h,bases in sections:
        for t in representatives:
            if t not in bases:certify_positive(t,bases,l,h,stats)
        print('certified',l,h,'candidates',len(bases),'interval tests',stats,flush=True)
    for t in representatives:
        if t!=b2:assert tail(t,K),t
    for t,s,l,h,bl,bh in [(b3,b4,Fraction(1),Fraction(2),'1.67436808463803','1.67436808463805'),
                              (b2,b3,Fraction(2),Fraction(5),'3.74370271201805','3.74370271201808')]:
        decreasing(t,s,l,h)
        _,a,b,_=diff_bounds(t,s,Fraction(bl),Fraction(bh))
        assert a.l>0 and b.u<0,(a,b)
        print('unique crossing',bl,bh)
    print('large weights verified from',K,'canonical representatives',len(representatives))

if __name__=='__main__':run()
