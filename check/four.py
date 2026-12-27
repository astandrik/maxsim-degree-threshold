"""Cross-check the executable Four encoder starting with raw coordinates.
Python standard library only. No floating point or Lean auxiliary graph.
To reproduce, pass the JSON printed by EmitFour.lean as argv[1].
"""
import json, sys
from itertools import combinations, product
from fractions import Fraction as F
from math import prod
from pathlib import Path
from collections import Counter
from copy import deepcopy

assert __debug__
HERE = Path(__file__).resolve().parent

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def raw(r,M):
    d,nums=r
    assert type(d) is int and 0<d<=2**50*M**16
    assert len(nums)==4 and all(type(u) is int and abs(u)<=d for u in nums)
    return tuple(F(u,d) for u in nums)

def polar(s):
    return F(4,5),F(3*s,5),0,0

def solve2(x,y,eps):
    # Solve the incidence equations afresh, using the derivative in a double root.
    def equation(t):
        return 1-(eps*t)**2,2*eps*t,eps*t*t/8
    a,b,c=equation(x)
    d,e,f=equation(y) if x!=y else (-2*eps**2*x,2*eps,eps*x/4)
    det=a*e-b*d
    assert det
    return (c*e-f*b)/det,(a*f-d*c)/det

def source(n,clauses):
    return sum(all(any((x>0)==bit[abs(x)-1] for x in c) for c in clauses)
               for bit in product([False,True],repeat=n))

def public_graph(clauses):
    v=sum(clauses,[])
    edges=[(i,j) for i,j in combinations(range(len(v)),2)
           if i//3==j//3 or v[i]==-v[j]]
    roots=[(i,) for i in range(len(v))]
    S=roots+[(*e,b) for e in edges for b in (0,1)]
    B=roots+edges
    return v,edges,S,B

def dpll(rows,variables):
    # Independent propositional oracle. Literal j+1 means a positive orientation.
    # Remove logically redundant supersets, then do unit branching and component splitting.
    cs=set(map(frozenset,rows))
    cs={c for c in cs if not any(d<c for d in cs)}
    def rec(cs,vs):
        if not cs:
            return 1<<len(vs),frozenset(vs)
        if frozenset() in cs:
            return 0,frozenset()
        unit=next((next(iter(c)) for c in cs if len(c)==1),None)
        if unit is None:
            touched={abs(x) for c in cs for x in c}
            seen={min(touched)}
            changed=True
            while changed:
                old=len(seen)
                for c in cs:
                    if any(abs(v) in seen for v in c):
                        seen.update(map(abs,c))
                changed=len(seen)!=old
            if len(seen)<len(vs):
                a={c for c in cs if abs(next(iter(c))) in seen}
                u,wa=rec(a,seen)
                if not u:
                    return 0,frozenset()
                v,wb=rec(cs-a,vs-seen)
                return u*v,wa|wb
            counts=Counter(abs(v) for c in cs for v in c)
            variable=max(touched,key=lambda v:(counts[v],-v))
            attempt=[variable,-variable]
        else:
            attempt=[unit]
        count=0
        world=frozenset()
        for signed in attempt:
            reduced={c-{-signed} for c in cs if signed not in c}
            n,w=rec(reduced,vs-{abs(signed)})
            if n and not count:
                world=w|({signed} if signed>0 else set())
            count+=n
        return count,world
    return rec(cs,set(range(1,variables+1)))

def check(sample,pkt):
    clauses=sample['clauses']
    v,E,S,B=public_graph(clauses)
    p,f,c=len(v),len(E),len(clauses)
    M=11*f+9*p+c
    N=8*f+7*p
    Q={tuple(key):(idx,val) for key,(idx,val) in pkt['query']}
    C={tuple(key):val for key,val in pkt['tokens']}
    assert M==len(Q)==len(pkt['query']) and N==len(C)==len(pkt['tokens'])
    eps=F(1,1024*M**3)
    gap=eps/(32*M*M)
    assert gap/4==F(1,2**17*M**5)
    top,discrete,sign,ts={},{},{},{}
    query,center={},{}
    for i,(rank,a) in Q.items():
        assert 1<=rank<=M
        t=ts[i]=F(rank,M)
        sign[i]=1 if i[0]<3 else -1
        q=query[i]=raw(a,M)
        assert dot(q,q)==1
        h=(eps*t)**2
        pol=polar(sign[i])
        r=2 if sign[i]==1 else 3
        assert q==tuple((pol[u]*(1-h)+2*eps*t*(r==u))/(1+h) for u in range(4))
        top[i]=F(1,4)+eps*t*t/(8*(1+h))
        discrete[i]=max(dot(q,polar(z)) for z in (-1,1))/4
    assert len(set(zip(sign.values(),ts.values())))==M
    for j,b in C.items():
        center[j]=raw(b,M)
        assert dot(center[j],center[j])<=F(1,16)
    pairs={tuple(key):vals for key,vals in pkt['lists']}
    assert len(pairs)==len(pkt['lists'])==N and set(pairs)==set(C)
    limbs=[]
    for j,pair in pairs.items():
        for s,b in zip((-1,1),pair,strict=True):
            assert raw(b,M)==tuple(x+y/4 if y else x for x,y in zip(center[j],polar(s)))
            assert b[0]==5*C[j][0]
            limbs.append(b[0])
    rival=raw(pkt['rival'],M)
    assert dot(rival,rival)<=1
    T=sum(dot(q,rival) for q in query.values())
    U=sum(top.values())
    U2=sum(top[i]-F(1,4)+discrete[i] for i in Q)
    assert 7*gap/16<=U-T<=9*gap/16
    assert F(27,64)*gap<=U2-T<=F(9,16)*gap
    assert U2-gap<T-gap/4<U2
    assert all(4*dot(q[1],b[1])>q[0]*b[0]
               for (_,q),(_,b) in combinations(Q.values(),2))
    G={i:set() for i in Q}
    group={j:[] for j in C}
    # All graph comparisons use exact raw rational products, including the list graph.
    for i,(_,a) in Q.items():
        den,vec=a
        maxval=top[i]-F(1,4)
        limit=maxval-(U-T)
        limit2=maxval-(U2-T)
        for j,(d,nums) in C.items():
            z=dot(vec,nums)
            u=den*d
            hit=z*limit.denominator >= u*limit.numerator
            assert hit==(z*limit2.denominator >= u*limit2.numerator)
            if hit:
                assert z*maxval.denominator == u*maxval.numerator
                G[i].add(j)
                group[j].append(i)
            else:
                wrong=maxval-gap
                assert z*wrong.denominator <= u*wrong.numerator
        assert 2<=len(G[i])<=3
    for j,ids in group.items():
        assert len(ids)==3
        x,y=sorted(ts[i] for i in ids if sign[i]>0)
        u,=(ts[i] for i in ids if sign[i]<0)
        assert y-x==F(1,M)
        r,s=solve2(x,y,eps)
        a,b=solve2(u,u,eps)
        assert dot(polar(1),center[j])==r and dot(polar(-1),center[j])==a
        assert center[j][2:]==(s,b)
    assert sum(map(len,G.values()))==3*N
    # Decode the circuit from the graph; check each edge against raw clause positions.
    def Ftok(s):return (1,0,*s)
    def Ttok(s):return (1,1,*s)
    def owner(s):return s[0] if len(s)==1 else s[s[2]]
    step={}
    H=dict(G)
    for s in S:
        assert H.pop((0,*s))=={Ftok(s),Ttok(s)}
        pair=H.pop((4,*s))
        assert len(pair)==2 and Ftok(s) in pair
        t,=pair-{Ftok(s)}
        assert t[:2]==(1,1)
        step[s]=t[2:]
    assert set(step)==set(step.values())
    for r in range(p):
        part={s for s in S if owner(s)==r}
        point=(r,)
        while part:
            assert point in part
            part.remove(point)
            point=step[point]
        assert point==(r,)
    for i in range(c):
        assert H.pop((3,i))=={(0,3*i+t) for t in range(3)}
    for block in B:
        if len(block)==1:
            ends=((0,*block),Ttok(block))
            middle={ends[0],Ftok(block)}
        else:
            ends=(Ftok((*block,0)),Ftok((*block,1)))
            middle={Ttok((*block,0)),Ttok((*block,1))}
        assert H.pop((1,*block))==middle
        for side,endpoint in enumerate(ends):
            aux={(2,side,b,*block) for b in (0,1)}
            assert H.pop((5,side,*block))==aux
            assert H.pop((2,side,0,*block))==aux
            assert H.pop((2,side,1,*block))==aux|{endpoint}
    assert not H
    idx={j:k+1 for k,j in enumerate(sorted(C))}
    constraints=[{sign[i]*idx[j] for j in hs} for i,hs in G.items()]
    ways,truth=dpll(constraints,N)
    # Independently count conflict-free choices, including repeated positions as distinct.
    choices=sum(all(x!=-y for x,y in combinations(bs,2)) for bs in product(*clauses))
    assert ways==choices*2**(2*len(B))
    sat=source(sample['vars'],clauses)
    assert bool(sat)==bool(ways)
    first=0
    tiebits=0
    if ways:
        # For every winning coloring the incident tokens with its sign reach the row maximum.
        # In this derived coloring each j must be the sole such witness in some row.
        one={j:[] for j in C}
        for i,hs in G.items():
            agree=[j for j in hs if (idx[j] in truth)==(sign[i]>0)]
            assert agree
            if len(agree)==1:
                one[agree[0]].append(i)
            # Wrong shifts cannot be contenders even at an incident center.
            bad=dot(query[i],polar(-sign[i]))/4
            assert bad<discrete[i]-gap
        assert all(one.values())
        assert U2-gap<T-gap/4 and U-gap<T-gap/4
        first=len(one)
        centered=U-F(M,4)
        fraction=(T-centered)/(U2-centered)
        assert 0<fraction<1
        # Every correct incident displacement reaches the maximum, since
        # it simultaneously maximizes the center term and the signed shift.
        assert sum(top[i]-F(1,4)+fraction*dot(query[i],polar(sign[i]))/4 for i in Q)==T
        tiebits=fraction.denominator.bit_length()
        # Check the runner-up directly on one such row per token.
        for j,ids in one.items():
            i=ids[0]
            d,vec=Q[i][1]
            wanted=top[i]-F(1,4)+discrete[i]
            lo=wanted-3*gap/16
            for k,(neg,pos) in pairs.items():
                den,nums=pos if idx[k] in truth else neg
                val=dot(vec,nums)
                if k==j:
                    assert val*wanted.denominator==wanted.numerator*d*den
                else:
                    assert val*lo.denominator<=lo.numerator*d*den
    return dict(rows=M,tokens=N,products=M*N,conflicts=f,assignments=sat,
                orientations=ways,selected_positions=choices,resets=first,flips=first,
                tied_witness_bits=tiebits,list_vectors=len(limbs),max_list_bits=max(limbs).bit_length(),
                max_bits=max(x[0].bit_length()for x in
                    [*C.values(),*(a for _,a in Q.values()),pkt['rival']]))

def main():
    samples=json.loads((HERE/'four-samples.json').read_bytes())
    packets=json.loads(Path(sys.argv[1]).read_bytes())
    out=[check(s,p) for s,p in zip(samples,packets,strict=True)]
    bad=0
    for kind in range(6):
        p=deepcopy(packets[0])
        if kind==0:p['query'][0][1][1][1][0]+=1
        if kind==1:p['tokens'][0][1],p['tokens'][1][1]=p['tokens'][1][1],p['tokens'][0][1]
        if kind==2:p['rival'][1][0]=0
        if kind==3:p['query'][0][1][0]+=1
        if kind==4:p['tokens'][2]=p['tokens'][1]
        if kind==5:p['lists'][0][1][1][1][3] += 1
        try:check(samples[0],p)
        except (AssertionError,KeyError,ValueError):bad+=1
        else:raise AssertionError('a damaged vector packet passed')
    counts={k:sum(v[k] for v in out) for k in ('rows','tokens','products','resets','flips','list_vectors')}
    counts.update(sat=sum(bool(v['assignments']) for v in out),cases=len(out),rejected=bad)
    assert 0<counts['sat']<len(out)
    print(json.dumps(dict(totals=counts,tests=out),sort_keys=True,indent=2))

if __name__=='__main__':
    main()
