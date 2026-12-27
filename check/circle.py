"""Black-box comparison of the five-coordinate integer encoder with a different construction.
Construct a chord by solving two linear equations. Check all pairs by scaled-integer arithmetic.
Only the given Boolean clauses, not the Lean auxiliary order, are used to infer incidence."""
from fractions import Fraction as F
from collections import Counter
from math import lcm
import json,sys,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cubic
from packets import samples
D=F(1,4)
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def raw(packet,M):
    den,a=packet
    assert len(a)==5 and all(type(x)is int and abs(x)<=den for x in a)
    assert type(den)is int and 1<=den<=2**27*M**9
    return tuple(F(x,den)for x in a)
def circle(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def chord(pts):
    if len(pts)==1:
        v=pts[0]
    else:
        assert len(pts)==2
        (x,y),(a,b)=pts
        det=x*b-y*a
        assert det
        v=((b-y)/det,(x-a)/det)
    assert all(dot(u,v)==1 for u in pts)
    return tuple(x/16 for x in v)
def code(i,n,m):
    h=m+1
    if i>=8*n*h:
        return 1,2*i
    v,j=divmod(i,8*h)
    if j==8*h-1:
        return 1,2*i-1
    if j<6*h and j%3==2:
        return 1,2*(8*h*v+6*h+j//3)
    return 0,i
def audit(sample,w):
    n=sample['vars'];clauses=sample['clauses'];m=len(clauses)
    if m==0:
        assert w is None
        return Counter(empty_excluded=1)
    M,J,H,S,_=cubic.build(n,clauses)
    rows=sorted(w['query'])
    assert [i for i,v in rows]==list(range(M))and len(J)==len(w['tokens'])
    d=1<<19
    delta=F(1,d*M**5)
    gap=F(1,1024*M**3)
    pole=(1-gap*gap)/(1+gap*gap)
    width=2*gap/(1+gap*gap)
    upper=D+width/16
    margin=width/F(128*M*M)
    T=M*upper-margin/2
    assert D*(1-pole)*M==margin/32
    assert delta<=margin/4
    rival=raw(w['rival'],M)
    assert dot(rival,rival)<=1
    qs=[];tags=[]
    for i,wq in rows:
        lane,t=code(i,n,m)
        z=F(t+1,2*M)
        v=circle(z)
        tags.append((lane,t,v))
        q=raw(wq,M)
        y=tuple(width*x for x in v)
        assert q==(S[i]*pole,)+((0,0)+y if lane else y+(0,0))
        assert dot(q,q)==1
        qs.append(q)
    assert sum(dot(x,rival)for x in qs)==T
    assert len({(a,b)for a,b,v in tags})==M
    ordered=sorted(J,key=lambda x:(x[0][0],x[0][1],-x[0][2],x[1]))
    count=Counter(tests=1,query=M,tokens=len(J),rivals=1,coordinates=5*(M+len(J)+1))
    for col,wc in zip(ordered,w['tokens'],strict=True):
        c=raw(wc,M)
        assert dot(c,c)<=F(1,16)
        indices=[i for i,r in enumerate(H)if col in r]
        assert len(indices)==3
        pairs=[]
        for s in [0,1]:
            part=[tags[i] for i in indices if tags[i][0]==s]
            if len(part)==2:assert abs(part[0][1]-part[1][1])==1
            pairs+=chord([p[2]for p in part])
        assert c==(0,*pairs)
    truth=cubic.clause_truth(n,clauses)
    count['sat'if truth else'unsat']+=1
    if truth:
        color=[(truth[v-1]*b if k==0 else (1 if k==2 else -1))for ((v,t,b),k)in ordered]
    # Use raw Lean packets directly. Each kept product equals upper - D exactly.
    maxima=[];ranks=[]
    for i,(_,wq) in enumerate(rows):
        keep=[];vals=[]
        bad=False;wrong=False
        for a,(col,wc) in enumerate(zip(ordered,w['tokens'],strict=True)):
            p=dot(wq[1],wc[1]);den=wq[0]*wc[0]
            hit=(col in H[i])
            if hit:
                assert p*16*width.denominator==den*width.numerator
                keep.append(a)
            else:
                cap=width/16-margin
                assert p*cap.denominator<=den*cap.numerator
            if truth:vals.append((F(p,den)+S[i]*color[a]*pole/4,a))
            delta_hi=F(p,den)+D
            if (float(M*upper)-float(upper)+float(delta_hi)>=float(T))!=hit:bad=True
            if (upper-delta_hi<=M*upper-T)!=hit:wrong=True
        assert len(keep)==len(H[i])>0 and not wrong
        count['pairs']+=len(J)
        count['float_bad_rows']+=int(bad)
        if truth:
            ranks.append(sorted(vals,reverse=True)[:2])
            maxima.append(ranks[-1][0][0])
    if truth:
        exact=sum(maxima)
        assert exact>T+delta
        # Any exact ties at the maximum are treated by returning to the second value.
        # For a fixed reset run over every row and account for the new value at the centre.
        for a,wc in enumerate(w['tokens']):
            total=F(0)
            for i,(first,second)in enumerate(ranks):
                den,q=rows[i][1]
                total+=max(F(dot(q,wc[1]),den*wc[0]),second[0]if first[1]==a else first[0])
            assert total<T-delta
            count['resets']+=1
    return count
def main():
    assert __debug__
    packets=json.loads(Path(sys.argv[1]).read_bytes())
    summary=Counter()
    trials=samples()
    for a,p in zip(trials,packets,strict=True):summary+=audit(a,p['five'])
    # Corrupt just one integer and just the identities of two centre vectors.
    x=packets[1]['five']
    for field in ['query','rival','tokens']:
        def toggle():
            if field=='query':x[field][0][1][1][0]^=1
            if field=='rival':x[field][1][0]^=1
            if field=='tokens':x[field][0],x[field][1]=x[field][1],x[field][0]
        toggle()
        try:audit(trials[1],x)
        except AssertionError:summary['mutations']+=1
        else:raise RuntimeError('mutation accepted')
        toggle()
    print(json.dumps(summary))
if __name__=='__main__':main()
