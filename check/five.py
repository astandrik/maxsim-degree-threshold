"""Adversarial check of the original 5D rational packets and the reviewer formula.

Only the integer coordinates and the source CNFs are read. No incidence graph,
coloring, anchor order, or DP schedule is an input. Standard library only.
Each factor is the exact local support, enclosed between integer multiples
of 2^-128. The optimizer eliminates variables on both endpoints.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import isqrt, prod
import json

assert __debug__
HERE = Path(__file__).resolve().parent
S = 2**128

def dot(u,v):
    return sum(x*y for x,y in zip(u,v,strict=True))

def point(packet):
    d, nums = packet
    assert len(nums)==5 and d>0 and all(type(x) is int and abs(x)<=d for x in nums)
    return tuple(F(x,d) for x in nums)

def bounds(c,b):
    # c + sqrt(b)/4, with exact rational inputs
    a = c*S
    rad = F(b)*S*S/16
    t = isqrt(rad.numerator//rad.denominator)
    return int(a//1)+t, int(-(-a//1))+t+(t*t != rad)

def plus(a,b):
    return a[0]+b[0], a[1]+b[1]

def all_assignments(dom, factors):
    # Each variable is a row. Its domain is all surviving tokens. Every
    # assignment, including mixed signs or unoccupied anchors, contributes.
    pending = set(range(len(dom)))
    largest = 0
    while pending:
        def bag(x):
            return tuple(sorted({k for args,_ in factors if x in args for k in args} - {x}))
        def complexity(x):
            return prod(len(dom[i]) for i in bag(x)),x
        x = min(pending,key=complexity)
        args = bag(x)
        largest = max(largest,complexity(x)[0])
        if largest>50000:
            raise RuntimeError('width outside the designated small-case test')
        here = [(k,f) for k,f in factors if x in k]
        factors = [(k,f) for k,f in factors if x not in k]
        assert here
        val = {}
        for key in product(*(dom[k] for k in args)):
            r = dict(zip(args,key,strict=True))
            trials = []
            for a in dom[x]:
                r[x]=a
                pair=(0,0)
                for fields,table in here:
                    pair=plus(pair,table[tuple(r[g] for g in fields)])
                trials.append(pair)
            val[key]=tuple(map(max,zip(*trials)))
        factors.append((args,val))
        pending.remove(x)
    out=(0,0)
    for args,table in factors:
        assert not args
        out=plus(out,table[()])
    return out,largest

def check(sample, data):
    clauses = sample["clauses"]
    Q = [point(p) for i,p in sorted(data['query'])]
    C = [point(p) for p in data['tokens']]
    y = point(data['rival'])
    M,N = len(Q),len(C)
    assert all(dot(q,q)==1 for q in Q)
    assert all(dot(c,c)<=F(1,16) for c in C) and dot(y,y)<=1
    B = 1024*M**3
    D = B*B+1
    gamma,beta = F(B*B-1,D),F(2*B,D)
    gap=F(16*M,D)
    assert gap/4 >= F(1,2**19*M**5)
    T = sum(dot(q,y) for q in Q)
    Sgn = sum(1 if a[0]>0 else -1 for a in Q)
    assert y[0]==F(M*(2*D+B-64),8*(B*B-1)*Sgn)
    assert T==F(M*(2*D+B-64),8*D)
    # Recover the graph from the actual rational comparison, for both models.
    z = [[dot(q,c) for c in C] for q in Q]
    def graph(radius):
        top=[max(row)+radius for row in z]
        U=sum(top)
        return U,[tuple(j for j,a in enumerate(row) if U-top[i]+a+radius>=T)
                  for i,row in enumerate(z)]
    U,dom=graph(F(1,4))
    U2,binary=graph(gamma/4)
    assert dom==binary and U-T==gap/2 and U2-T==15*gap/32
    assert all(1<=len(d)<=3 for d in dom)
    assert all(U-(max(row)-a)<=U-gap for i,row in enumerate(z)
               for j,a in enumerate(row) if j not in dom[i])
    for i,row in enumerate(z):
        assert all(row[j]==beta/16 for j in dom[i])
    cols=[tuple(i for i,J in enumerate(dom) if j in J) for j in range(N)]
    assert all(len(t)==3 for t in cols)
    # The two positive incidences of each column lie in orthogonal tracks.
    for t in cols:
        i,k=(i for i in t if Q[i][0]>0)
        assert dot(Q[i],Q[k])==gamma**2
    sat = any(all(any(bits[abs(x)-1] == (x>0) for x in c) for c in clauses)
              for bits in product([False,True],repeat=sample['vars']))
    factors=[]
    zero=[]
    for j,args in enumerate(cols):
        tab,center={},{}
        for key in product(*(dom[g] for g in args)):
            use=[Q[k] for k,x in zip(args,key) if x==j]
            v=tuple(sum(u[h] for u in use) for h in range(5))
            tab[key]=bounds(dot(v,C[j]),dot(v,v))
            center[key]=bounds(dot(v,C[j]),0)
        factors.append((args,tab))
        zero.append((args,center))
    (lo,hi),peak=all_assignments(dom,factors)
    assert hi-lo<=2*N
    count=0
    if sat:
        # Independent of any choices of assignment or signs inside the DP.
        pair=M-N
        a,b=bounds(U-F(pair,2),pair*pair*(2+2*gamma**2))
        assert max(lo,a)<=min(hi,b) and F(lo,S)>T+gap/4
        cross=F(B*B-31,B*B-1)
        assert 0<cross<1 and M*(beta/16+gamma*cross/4)==T
        # Check the upper bound after a reset by re-optimizing all choices.
        for j in range(N):
            trial=factors.copy()
            trial[j]=zero[j]
            (_,top),_=all_assignments(dom,trial)
            assert F(top,S)<U-gap
            count+=1
    else:
        assert F(hi,S)<U-gap
    return dict(M=M,N=N,sat=sat,degree_pairs=sum(map(len,dom)),admissible_assignments=prod(map(len,dom)),
                filtered_score_lo=lo,filtered_score_hi=hi,dp_largest_table=peak,
                resets=count,tie_scale=str(cross) if sat else None)

def main():
    samples=json.loads((HERE/'five-samples.json').read_bytes())
    packets=json.loads((HERE/'five-vectors.json').read_bytes())
    rows=[check(a,b) for a,b in zip(samples,packets,strict=True)]
    assert sum(w['sat'] for w in rows)==4
    assert sum(w['resets'] for w in rows)==132
    # Reversing one entire clause changes satisfiability. The DP must notice.
    bad=dict(samples[2],clauses=[[1,1,1],[1,1,1]])
    try:
        check(bad,packets[2])
    except AssertionError:
        pass
    else:
        raise AssertionError('changed SAT status not detected')
    print(json.dumps(dict(scale=S,results=rows,rejected_mutations=1),indent=2,sort_keys=True))

if __name__=='__main__':
    main()
