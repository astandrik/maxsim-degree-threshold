"""Two one-dimensional balls. Exact direct test by interval breakpoints versus strict-cap cuts.
No floating-point samples are used for the equivalence.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations,product
def ge(x,T,equal):return x>=T if equal else x>T
def witness(P,N,X,Y,T,equal):
    # For fixed y the extreme scores as x varies occur at X endpoints or at x=y.
    # Their ordering is immaterial. Variation changes at an endpoint crossing.
    # Whether the upper value passes changes only when an endpoint line hits T.
    l,h=X; a,b=Y
    points={a,b,l,h}
    for v in (l,h):
        if N:points.add((P*v-T)/N)
        if P:points.add((N*v+T)/P)
    cuts=sorted(v for v in points if a<=v<=b)
    for y in cuts+[(u+v)/2 for u,v in zip(cuts,cuts[1:])]:
        vals=[P*max(x,y)-N*min(x,y) for x in (l,h,y) if l<=x<=h]
        if max(vals)>min(vals)and ge(max(vals),T,equal):return True
    return False
def cap(P,N,X,Y,T,equal,sign,relax=False):
    l,h=X;a,b=Y
    # The candidate column's own support always equals the tested limit.
    left=right=True
    if sign==1 and b>h:
        b=h;right=relax
    if sign==-1 and a<l:
        a=l;left=relax
    if a>b or (a==b and not(left and right)):return False
    cand=((P*h-N*a,left or not N),(P*b-N*l,right or not P))
    return any(v>T or v==T and equal and att for v,att in cand)
def solve(case):
    P,N,size=case
    count=Counter(); seam=None
    assert P+N>0 and __debug__
    dom=list(combinations(map(Q,range(-size,size+1)),2))
    for X,Y in product(dom,repeat=2):
        for tt in range(-2*size*(N+P),2*size*(N+P)+1):
            t=Q(tt,2)
            for eq in [True,False]:
                w=witness(P,N,X,Y,t,eq)
                pred=any(cap(P,N,X,Y,t,eq,sign) for sign in [1,-1] if (P if sign==1 else N))
                assert pred==w,(P,N,X,Y,t,eq,pred,w)
                count['inputs']+=1;count['needed']+=int(w)
                if eq and w!=witness(P,N,X,Y,t,False):count['ties']+=1
                alt=any(cap(P,N,X,Y,t,eq,sign,True) for sign in [1,-1]if (P if sign==1 else N))
                if alt!=w:
                    count['closed_error']+=1
                    if not seam:seam=([int(v)for v in X+Y],str(t),eq)
    return dict(case=case,**count,first_wrong_closure=seam)
