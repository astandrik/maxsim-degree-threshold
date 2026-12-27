"""Compare executable Lean integer packets with rational definitions, without numerical tolerances."""
from pathlib import Path
from fractions import Fraction as F
import sys,random,json,collections
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cubic
from brute import col,ip
def samples():
 v=[]
 for seed,n,m,N in json.loads(Path(__file__).with_name('cubic.json').read_bytes()):
    rng=random.Random(seed)
    for b in range(N):
        clauses=[tuple(rng.choice([-1,1])*rng.randint(1,n) for _ in range(3)) for _ in range(m)]
        if b%4==1 and m>=2:clauses[:2]=[(1,1,1),(-1,-1,-1)]
        if b%4==2 and m>0:clauses[-1]=(1,-1,1)
        v.append(dict(vars=n,clauses=clauses))
 return v
def read(row,n):
 d,x=row
 assert len(x)==6 and 1<=d<=2**31*n**18 and all(abs(q)<=d and type(q)==int for q in x)
 return tuple(F(a,d)for a in x)
def validate(samples,packets):
 d=collections.Counter()
 assert len(samples)==len(packets)
 for sample,w in zip(samples,packets,strict=True):
    n=sample['vars'];clauses=sample['clauses']
    M,J,ad,S,triples=cubic.build(n,clauses)
    assert M==len(w['query']) and len(w['tokens'])==len(J)
    assert sorted(i for i,_ in w['query'])==list(range(M))
    e=F(1,16384*M**5)
    h=e/F(128*M**4)
    t=F(M,4)-h/2
    target=F(5,4)*t/M
    assert read(w['rival'],M)==(target,0,0,0,0,0)
    for i,r in w['query']:
        s=F(i+1,M)
        p=tuple(e*s**k for k in range(1,5))
        b=ip(p,p)
        g=(1-b)/(1+b)
        expected=(g*F(4,5),g*S[i]*F(3,5),*[2*x/(1+b)for x in p])
        assert read(r,M)==expected
    ordered=sorted(J,key=lambda x:(x[0][0],x[0][1],-x[0][2],x[1]))
    for j,r in zip(ordered,w['tokens'],strict=True):
        x,y,z=triples[j]
        expected=col(None,[F(i,M)for i in [x,y,z,z]],e)
        assert read(r,M)==expected
    d.update(sat_inputs=1,rows=M,centres=len(J),rivals=1,coordinates=6*(M+len(J)+1))
 return dict(d)
def main():
 assert __debug__
 a=samples()
 if len(sys.argv)==1:print(json.dumps(a));return
 p=json.loads(Path(sys.argv[1]).read_bytes())
 out=validate(a,p)
 # Negative controls at fixed count. Altering one value or swapping rows is unacceptable.
 def reject():
    try:validate(a,p)
    except AssertionError:return
    raise RuntimeError('invalid packet accepted')
 x=p[0]
 for field in ('tokens','query'):
    r=x[field]
    r[0],r[1]=r[1],r[0]
    if field=='query':r[0][0],r[1][0]=r[1][0],r[0][0]
    reject()
    if field=='query':r[0][0],r[1][0]=r[1][0],r[0][0]
    r[0],r[1]=r[1],r[0]
 x['rival'][1][0]+=1;reject()
 out.update(rejected_mutants=3)
 print(json.dumps(out))
if __name__=='__main__':main()
