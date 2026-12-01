"""Certified complete one-heavy broom phase diagram for any supplied leaf count.
Place check_seven.py in the same directory, or add its directory to PYTHONPATH.
Uses its fixed-point log routine. Python >= 3.11; do not disable assertions.
"""
from functools import cache
from fractions import Fraction as Q
import sys
from check_seven import ln, num, rat, I

class Phase:
    def __init__(self,n):
        assert n>=3
        self.n=n
        self.m=n-1
        self.C=ln(2)
        self.alpha=[None]+[num(1)-self.C*ln(s+1).inv() for s in range(1,n)]
        self.ties=[]
        self.segments=[]
        self.calls=0

    @cache
    def values(self,s,w):
        # P=cA; J=P/(c B).
        m=self.m
        def H(j):return rat(w+j)*ln(w+j)-rat(w)*ln(w)
        def dH(j):return ln((w+j)/w)
        p=H(m)-self.alpha[s]*H(s)
        dp=dH(m)-self.alpha[s]*dH(s)
        b=rat((m-s+1)*(w+Q(m+s,2)))
        return p,dp,b

    def compare(self,s,t,l,r):
        # P is increasing and concave: H_m' >= H_s' >= 0 and
        # H_m''=-m/(w(w+m)) <= H_s'' <= 0, with alpha in [0,1).
        m=self.m
        p,dp,b=self.values(s,l);P,dP,B=self.values(s,r)
        q,dq,g=self.values(t,l);Q_,dQ,G=self.values(t,r)
        left=p*g-q*b
        right=P*G-Q_*B
        slope=I(dP.l,dp.u)*I(g.l,G.u)+I(p.l,P.u).times(m-t+1)-I(dQ.l,dq.u)*I(b.l,B.u)-I(q.l,Q_.u).times(m-s+1)
        half=rat((r-l)/2)
        lower=min(left.l+(I(min(0,slope.l),0)*half).l,right.l-(I(0,max(0,slope.u))*half).u)
        return lower,left,right,slope

    def cover(self,l,r,survivors):
        self.calls+=1
        ctr=(l+r)/2
        f=lambda s: self.values(s,ctr)
        # Ranking is heuristic only; all eliminations are certified independently.
        pivot=min(survivors,key=lambda s:f(s)[0].l/f(s)[2].u)
        rest=[s for s in survivors if s!=pivot and self.compare(s,pivot,l,r)[0]<=0]
        if not rest:
            self.segments.append((l,r,pivot));return
        if len(rest)==1:
            other=rest[0]
            t,s=sorted([pivot,other])
            lo,vl,vr,d=self.compare(t,s,l,r)
            if (d.u<0 or d.l>0) and (vl.l>0 and vr.u<0 or vl.u<0 and vr.l>0):
                leftwin=s if vl.l>0 else t
                rightwin=t if vr.u<0 else s
                a,b=l,r
                while b-a>Q(1,10**10):
                    x=(a+b)/2
                    _,v,_,_=self.compare(t,s,x,x)
                    assert v.u<0 or v.l>0
                    if (v.l>0)==(vl.l>0):a=x
                    else:b=x
                self.ties.append((a,b,leftwin,rightwin))
                self.segments.append((l,a,leftwin))
                self.segments.append((b,r,rightwin))
                return
            if (d.u<0 or d.l>0) and (vl.l>0 and vr.l>0 or vl.u<0 and vr.u<0):
                self.segments.append((l,r,s if vl.l>0 else t));return
        assert r-l>Q(1,10**15), (l,r,rest,pivot)
        pool=rest+[pivot]
        self.cover(l,ctr,pool)
        self.cover(ctr,r,pool)

    def tail(self,K):
        # For w>=K and L=1+ln w, P_s >=(m-alpha_s*s)L, P_1<=m(L+m/K).
        # This follows by integration of 1+ln(w+x) over [0,s] and [s,m].
        # B_1>=mw, B_s/w<=(m-s+1)(1+(m+s)/(2K)).
        m=self.m
        for s in range(2,self.n):
            z=rat((m-s+1)*(1+Q(m+s,2*K)))
            delta=num(m)-self.alpha[s].times(s)-z
            if delta.l<=0 or (delta*(num(1)+ln(K))-z*rat(Q(m,K))).l<=0:return False
        return True

    def run(self):
        K=2
        while not self.tail(K):K*=2
        self.cover(Q(1),Q(K),list(range(1,self.n)))
        assert self.segments[0][0]==1 and self.segments[-1][1]==K and self.segments[-1][2]==1
        roots={(a,b):(i,j) for a,b,i,j in self.ties}
        for (_,b,i),(c,_,j) in zip(self.segments,self.segments[1:]):
            if c==b:assert i==j
            else:assert roots[b,c]==(i,j)
        return self.ties

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        problem=Phase(n)
        for a,b,i,j in problem.run():
            # Floats below are for display. Fractions are the certified endpoints.
            print(n,i+1,'->',j+1,'[',a,',',b,']',format(float((a+b)/2),'.9f'))
        print('full broom envelope certified', n, 'interval tests',problem.calls,flush=True)
        problem.values.cache_clear()
