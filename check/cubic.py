"""Second implementation of the *strengthened* construction on an integer lattice.
It builds a graph from the clauses and a second one from six raw dot products.
Checks strict separation, including the actual one-vector rival. No unknown files.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import product,combinations_with_replacement as combos
from functools import lru_cache
from math import prod
import random

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))
def question(t,M,K,positive):
    v=[t**h*M**(4-h) for h in range(1,5)]
    A=dot(v,v)
    z=K*K-A
    raw=(4*z,(3 if positive else -3)*z,*[10*K*w for w in v])
    den=5*(K*K+A)
    assert dot(raw,raw)==den*den
    assert 0<den<=2**31*M**18
    return raw,den
def centre(x,y,z,M,K):
    # Three distinct grid hits. The first two must be consecutive for sign safety.
    by=(x+y)*z*z+2*x*y*z
    bz=x*y+2*z*(x+y)+z*z
    bw=x+y+2*z
    R=32768*M**5
    raw=(-5*x*y*z*z,0,R*M*by,-R*M**2*bz,R*M**3*bw,-R*M**4)
    assert 16*dot(raw,raw)<=(128*K)**2
    return raw
def clause_truth(n,clauses):
    for bits in product([-1,1],repeat=n):
        if all(any((x>0)==(bits[abs(x)-1]>0)for x in c) for c in clauses):
            return bits
def build(n,clauses):
    # Triples ordered independently by row names, using literal copies in each CNF clause.
    k=len(clauses);H=k+1
    m=n*8*H+k
    rows={}
    for v in range(1,n+1):
        for t in range(H):
            for sign in [1,-1]:
                j=v,t,sign
                a,b=(j,1),(j,2)
                rows[('n',j)]=(-1,{a,b})
                rows[('p',j)]=(1,{a,b})
                used=t<k and v*sign in clauses[t]
                rows[('f',j)]=(1,{a,b} | (set() if used else {(j,0)}))
        for t in range(H):
            rows[('+',v,t)]=(1,{((v,t,1),0),((v,(t-1)%H,-1),0)})
            rows[('-',v,t)]=(-1,{((v,t,1),0),((v,t,-1),0)})
    for t,c in enumerate(clauses):
        rows[('o',t)]=(1,{((abs(x),t,1 if x>0 else -1),0) for x in c})
    assert len(rows)==m
    signs,edge=zip(*rows.values())
    cols=sorted(set.union(*edge))
    assert len(cols)==6*n*H and max(map(len,edge))<=3
    triples={}
    for j in cols:
        ids=[i for i,d in enumerate(edge,start=1)if j in d]
        assert len(ids)==3
        x,y,z=ids
        # For the regular links use the pair of link rows, exactly as in Lean.
        if j[1]:
            pass
        elif j[0][1]==k and j[0][2]==-1:
            assert y==x+1
        else:
            label=[i for i in ids if list(rows)[i-1][0]in ('+','-')]
            x,y=label;z,=set(ids)-set(label)
        assert y==x+1
        triples[j]=(x,y,z)
    return m,cols,edge,signs,triples
def check(n,clauses,run,corrupt=''):
    M,J,ad,S,triples=build(n,clauses);K=2**14*M**9
    G=Q(1,128*K);threshold=Q(M,4)-G/2;D=G/8
    V=[question(i+1,M,K,s==1)for i,s in enumerate(S)]
    centers={}
    mutated=False
    for j,(x,y,z) in triples.items():
        if corrupt=='seam'and not mutated and not j[1]and j[0][1]==len(clauses)and j[0][2]==-1:
            y,z=z,y;mutated=True
        C=centre(x,y,z,M,K)
        if corrupt=='flip'and not mutated:
            C=C[:-1]+(-C[-1],);mutated=True
        centers[j]=C
    opp=Q(5*(64*M*K-1),1024*M*K)
    if corrupt=='rival':opp*=Q(999,1000)
    rival=sum(Q(q[0],d)for q,d in V)*opp
    if not threshold-G/64<=rival<=threshold:raise ValueError('rival1')
    dots=[{j:Q(dot(q,centers[j]),d*128*K) for j in J}for q,d in V]
    mx=[max(r.values())+Q(1,4)for r in dots]
    tot=sum(mx)
    assert tot<threshold+3*G/4
    floating_miss=0
    for i,(vals,u) in enumerate(zip(dots,mx)):
        lo=rival-(tot-u)-Q(1,4)
        if {j for j,c in vals.items() if c>=lo}!=ad[i]:raise ValueError('screen')
        if not all(abs(c-lo)>D for c in vals.values()):raise ValueError('gap')
        if any((float(tot)-float(u)+float(c+Q(1,4))>=float(rival))!=(j in ad[i])for j,c in vals.items()):floating_miss+=1
        if any(c<0 if j in ad[i]else c>-G for j,c in vals.items()):raise ValueError('incidence')
    # Every outcome within the margin needs the winning sign and a single cycle row per column.
    for j in J:
        used=[S[i]for i in range(M) if j in ad[i]]
        assert sorted(used)==[-1,1,1]
    if corrupt:raise AssertionError('false branch was accepted')
    assignment=clause_truth(n,clauses)
    if assignment:
        color={j:(assignment[j[0][0]-1]*j[0][2] if not j[1] else (1 if j[1]==2 else -1)) for j in J}
        # Exact world score, no use of independent endpoints to select the winning column.
        best=[]
        for row,(q,d) in zip(dots,V,strict=True):
            bias={s:Q(4*q[0]+3*s*q[1],20*d)for s in (-1,1)}
            vals=[(row[j]+bias[color[j]],j)for j in J]
            best.append(sorted(vals,reverse=True)[:2])
        score=sum(x[0][0]for x in best)
        assert score>rival+D
        if run:
            for j in J:
                new=sum(max(row[j],z[1][0] if z[0][1]==j else z[0][0]) for row,z in zip(dots,best,strict=True))
                assert new<rival-D
    return dict(tests=1,yes=int(bool(assignment)),no=int(not assignment),resets=len(J) if assignment and run else 0,
        rows=M,cols=len(J),tests_of_edges=M*len(J),binary64_wrong_rows=floating_miss)
def solve(case):
    seed,n,m,count=case
    rng=random.Random(seed)
    out=Counter()
    for b in range(count):
        clauses=[tuple(rng.choice([-1,1])*rng.randint(1,n) for _ in range(3)) for _ in range(m)]
        if b%4==1 and m>=2:clauses[:2]=[(1,1,1),(-1,-1,-1)]
        if b%4==2 and m>0:clauses[-1]=(1,-1,1)
        out.update(check(n,clauses,True))
    return dict(case=case,**out)
