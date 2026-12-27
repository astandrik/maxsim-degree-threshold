"""Run all the independent, deterministic, local tests without Research Lab."""
from pathlib import Path
import collections,importlib,sys,json
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P))
def main():
 assert __debug__
 for name in ['endpoint','brute','cubic']:
    ref=json.loads((P.parent/'results'/(name+'.json')).read_bytes())
    tests=json.loads((P/(name+'.json')).read_bytes())
    assert [z['case']for z in ref]==tests and len({str(t)for t in tests})==len(tests)
    f=importlib.import_module(name)
    results=[f.solve(t) for t in tests]
    assert json.loads(json.dumps(results))==ref
    out=collections.Counter()
    for z in results:out.update({k:v for k,v in z.items() if type(v)is int})
    print('PASS',name,dict(out),flush=True)
if __name__=='__main__':main()
