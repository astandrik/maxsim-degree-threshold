"""Standalone additional audit of counterexamples, corrupted polynomials and ranking ties."""
from pathlib import Path
import sys,json,hashlib,collections
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cubic,endpoint

def graph():
    # One Boolean variable, one clause x or x or x, from the checked executable.
    M,cols,inc,S,roots=cubic.build(1,[(1,1,1)])
    K=16384*M**9
    q=[cubic.question(i+1,M,K,S[i]==1) for i in range(M)]
    def dots(flip=False,wrong=False):
        u=[]
        for row,d in q:
            v=[]
            for j in cols:
                x,y,z=roots[j]
                if wrong and j==((1,1,-1),0):y,z=z,y
                t=cubic.centre(x,y,z,M,K)
                if flip:t=(*t[:-1],-t[-1])
                v.append(F(cubic.dot(row,t),d*128*K)+F(1,4))
            u.append(v)
        return u
    r=F(5*(64*M*K-1),1024*M*K)*sum(F(x[0],d)for x,d in q)
    def test(u,rv):
        U=sum(map(max,u))
        return [(i,j)for i,row in enumerate(u)for j,v in zip(cols,row,strict=True)
           if (U-max(row)+v>=rv)!=(j in inc[i])]
    exact=dots()
    assert not test(exact,r)
    bad1=test(dots(wrong=True),r);bad2=test(dots(flip=True),r);bad3=test(exact,r*F(999,1000))
    assert bad1 and bad2 and bad3
    U=sum(map(max,exact))
    floating=[]
    for i,row in enumerate(exact):
        for j,v in zip(cols,row,strict=True):
            w=float(U)-float(max(row))+float(v)
            if (w>=float(r))!=(j in inc[i]):
                floating.append(dict(row=i,token=j,exact_negative_margin=str(U-max(row)+v-r),
                    approximate_score=repr(w),approximate_rival=repr(float(r))))
    assert floating
    return dict(rows=M,columns=len(cols),errors_wrong_roots=len(bad1),errors_flip=len(bad2),
                errors_rival=len(bad3),first_binary64_failure=floating[0])
def interval():
    a=(F(-2),F(-1));b=(F(-1),F(0));t=F(-2)
    assert not endpoint.witness(1,0,a,b,t,True)
    assert not endpoint.cap(1,0,a,b,t,True,1)
    assert endpoint.cap(1,0,a,b,t,True,1,True)
    # The same strict-interior distinction when the clipped supremum is a tie.
    return dict(first='[-2,-1]',second='[-1,0]',threshold=-2,closed_claim=True,necessary=False)
def nonsmooth():
    # q=e1, w=e2. v=q+w. Body [0,1]^2, translated by (0,-3).
    # If F=3 then p=(1,1) and the candidate j is immaterial.
    from itertools import product
    boxes=list(product([F(0),F(1,2),F(1)],repeat=2))
    def score(p,j):
        return max(p[0],j[0])+max(sum(p),sum(j)-3)
    assert all((score(p,j)==3)==(p==(1,1)) for p,j in product(boxes,repeat=2))
    return dict(sample=81,common_first_cap=1,threshold=3)
def main():
    assert __debug__
    print(json.dumps(dict(graph=graph(),interval=interval(),corner=nonsmooth()),indent=1))
if __name__=='__main__':main()
