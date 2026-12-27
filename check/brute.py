"""Independent finite audits. Standard library only. No Lean or floating-point oracle."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product, combinations_with_replacement
from math import isqrt,prod
from functools import lru_cache
import random,json,sys

A,B,R,K=F(4,5),F(3,5),F(1,4),F(1,64)
U=1<<112
def ip(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def shift(vec,sign):return add(vec,(R*A,R*sign*B,0,0,0,0))
def lin(s):return s.numerator*U//s.denominator
def sqrtfloor(s):return isqrt((s.numerator*U*U)//s.denominator)
def honest(Q,C,X,f,th):
    vals=[max(ip(x,q) for x in X)for q in Q]
    assert sum(vals)>th
    assert max(vals)<R
    for j,v in enumerate(C):
        i=next(i for i,z in enumerate(f) if j in z)
        moved=add(v,tuple(y*R for y in Q[i]))
        assert ip(moved,Q[i])>vals[i]
def direct(Q,C):
    """All assignments via subset DP. No graph, SAT formula, centres' labels or screening.
    Each score is enclosed by floor(<qsum,c>) + floor(radius*norm qsum) in units 2^-112,
    with less than 2 ulps per column. The empty query subset costs exactly zero."""
    m=len(Q)
    k=1<<m
    sums=[(0,)*6]
    for q in Q:sums += [add(s,q) for s in sums]
    norm=[sqrtfloor(F(ip(v,v))*R**2)for v in sums]
    for j,c in enumerate(C):
        vals=[lin(ip(v,c))+p for v,p in zip(sums,norm,strict=True)]
        if j==0:
            dp=vals
            continue
        prev=dp
        dp=prev.copy()
        for mask in range(1,k):
            a=mask
            s=dp[mask]
            while a:
                cost=prev[mask^a]+vals[a]
                if cost>s:s=cost
                a=(a-1)&mask
            dp[mask]=s
    return F(dp[-1],U),F(dp[-1]+2*len(C),U)
def sat(n,formula):
    for bits in product((-1,1),repeat=n):
        if all(any(bits[abs(v)-1]==(1 if v>0 else -1) for v in clause)for clause in formula):return bits
def grid(n,clauses):
    """Rectangular version, one spacer per variable. Make rows directly."""
    rows=[];label=[];width=len(clauses)+1
    for v in range(n):
        start=2*v*width
        for k in range(width):
            p=start+2*k
            rows.extend([{p,start+2*((k-1)%width)+1},{p,p+1}]);label.extend([v+1,-(v+1)])
    for i,clause in enumerate(clauses):
        rows.append({2*((abs(v)-1)*width+i)+int(v<0)for v in clause})
    return rows,label
def thin(n,clauses):
    """Original linear-size version. Rotate each alternating implication cycle."""
    rows=[];label=[];cl=[set()for c in clauses]
    for v in range(1,n+1):
        start=len(label)
        for ci,c in enumerate(clauses):
            for u in c:
                if v==abs(u):
                    cl[ci].add(len(label)+int(u<0));label.extend([v,-v])
        if len(label)==start:continue
        cut=next(j for j in range(start,len(label)) if all(j not in c for c in cl))
        cycle=list(range(cut,len(label)))+list(range(start,cut))
        for j,k in zip(cycle,cycle[1:]+cycle[:1],strict=True):
            rows.append({j,k})
    rows+=cl
    return rows,label
def col(sign,roots,eps):
    cs=[1]
    for z in roots:
        cc=[0]*(1+len(cs))
        for i,u in enumerate(cs):
            cc[i]-=z*u;cc[i+1]+=u
        cs=cc
    assert cs[-1]==1
    v=tuple(-K*t for t in [2*eps*cs[0]/A,0,*cs[1:]])
    assert F(ip(v,v))<=F(1,4)**2
    return v
def problem(n,formula,mode):
    rows,labels=(grid if mode=='grid'else thin)(n,formula)
    m=len(rows);z=[F(i+1,m) for i in range(m)];eps=F(1,(1<<14)*m**5)
    gap=K*eps/(2*m**4)
    threshold=m*R-gap/2
    q=[]
    for i,ids in enumerate(rows):
        sign=1 if i>=m-len(formula) else (-1 if labels[min(ids)]>0 else 1)
        if mode=='grid'and i<m-len(formula):sign=1 if i%2==0 else -1
        if mode=='thin'and i<m-len(formula):
            j,k=sorted(ids)
            # The pair adjacent across the slot-cycle seam links N to P.
            sign=-1 if j%2==0 and k==j+1 else 1
            if ids==rows[i-1]and i>0 and labels[j]==-labels[k]:sign=-sign
        y=[z[i]**b for b in range(1,5)]
        h=sum((eps*a)**2 for a in y)
        g=(1-h)/(1+h)
        v=(g*A,sign*g*B,*[2*eps*a/(1+h) for a in y])
        assert ip(v,v)==1
        q.append(v)
    c=[]
    for j,lit in enumerate(labels):
        ix=[i for i in range(m) if j in rows[i]]
        assert 2<=len(ix)<=3
        a,b=ix[:2]
        if len(ix)==3:assert b==a+1
        roots=[z[a],z[b]]+([z[ix[2]]]*2 if len(ix)==3 else [z[a],z[b]])
        c.append(col(lit,roots,eps))
    mat=[[ip(a,b)+R for b in c] for a in q]
    u=sum(map(max,mat))
    kept=[{j for j,y in enumerate(w)if u-max(w)+y>=threshold}for w in mat]
    assert rows==kept
    for i,w in enumerate(mat):
        for j,y in enumerate(w):
            assert R<=y<=R+8*K*eps**3 if j in rows[i] else y<=R-gap
    # An admissible rival independent of the graph, realized by a single vector.
    rival=threshold/sum(a[0]for a in q)
    assert 0<rival<1
    assert sum(a[0]*rival for a in q)==threshold
    return rows,labels,q,c,threshold,gap
def solve(case):
    assert __debug__
    n,m,method=case
    atoms=tuple(range(-n,0))+tuple(range(1,n+1))
    allclauses=list(combinations_with_replacement(atoms,3))
    D=Counter()
    for clauses in combinations_with_replacement(allclauses,m):
        bits=sat(n,clauses)
        rows,labs,q,c,t,g=problem(n,clauses,method)
        if bits is not None:
            X=[shift(x,bits[abs(l)-1]*(1 if l>0 else -1))for l,x in zip(labs,c)]
            honest(q,c,X,rows,t+g/4)
        if len(q)<=11:
            lo,hi=direct(q,c)
            assert (lo>t+g/4 if bits is not None else hi<t-g/4),(clauses,method,lo,hi,t,g)
            D['no_screen_dp']+=1
        D['yes'if bits is not None else'no']+=1
        D['products']+=len(q)*len(c)
        D['checks']+=1
    return dict(case=case,**D)
