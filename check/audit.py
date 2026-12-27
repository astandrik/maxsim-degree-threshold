"""Fail closed on every named axiom result, statement mismatch, or missing owner."""
import sys,hashlib,json,re
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from plan import plan,HOME,L,check,sha
def validate(req,msgs,names):
 if req!=['import MaxSim']+['#print axioms '+name for name in names]or len(msgs)!=len(names):raise ValueError('axiom query coverage')
 amap={}
 for n,(expected,msg)in enumerate(zip(names,msgs,strict=True),2):
    if msg['severity']!='information'or msg['pos']['line']!=n:raise ValueError('line or severity')
    a=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg['data'].strip())
    if not a or a[1]!=expected:raise ValueError('identity '+expected)
    axes=a[2].split(', ')if a[2]is not None else []
    if a[2]is not None and not a[2]:raise ValueError('empty axiom field')
    if len(set(axes))!=len(axes) or not set(axes)<={'propext','Classical.choice','Quot.sound'}:raise ValueError('axioms '+str(axes))
    amap[expected]=axes
 if list(amap)!=names:raise ValueError('duplicate name')
 return amap
def types(rows,must):
 if len(rows)!=len(must):raise ValueError('count')
 out={}
 for line,(name,row) in enumerate(zip(must,rows,strict=True),4):
    if not (row['pos']['line']==line and row['severity']=='information'and row['data'].startswith(('@'+name+' :',name+' :'))):raise ValueError(name)
    out[name]=row['data']
 return out
def no(ok,*args):
 try:ok(*args)
 except (ValueError,AssertionError):return 1
 raise RuntimeError('negative control survived')
def records(path):
 return [json.loads(x)for x in path.read_text().splitlines()]
def freeze_or_check(where,freeze=False):
 spec=plan();assert spec==json.loads((check/'manifest.json').read_bytes())
 names=spec['decls'];must=spec['must']
 ax=(check/'Axioms.lean').read_text().splitlines()
 msg=records(where/'axioms.jsonl');tc=records(where/'types.jsonl')
 z=validate(ax,msg,names);t=types(tc,must)
 expected={'axioms':z,'types':t}
 if freeze:
    with (check/'reference.json').open('x')as f:json.dump(expected,f,indent=1,ensure_ascii=False)
 data=json.loads((check/'reference.json').read_bytes())
 assert data==expected
 # Swap two different outputs retaining their sequence numbers and records.
 idx=names.index('MaxSim.Cubic.reduction')
 other=names.index('MaxSim.Model.two_slots')
 count=no(validate,ax[:idx+1]+ax[idx+2:],msg[:idx]+msg[idx+1:],names)
 def mutate(seq,ix,s):
    return seq[:ix]+[dict(seq[ix],data=s)]+seq[ix+1:]
 count+=no(validate,ax,mutate(msg,idx,msg[other]['data']),names)
 count+=no(validate,ax,mutate(msg,idx,"'"+names[idx]+"' depends on axioms: [propext, sorryAx]"),names)
 count+=no(validate,ax,mutate(msg,idx,"'"+names[idx]+"' depends on axioms: [native, Quot.sound]"),names)
 count+=no(validate,ax,mutate(msg,idx,"'"+names[idx]+"' maybe empty"),names)
 count+=no(validate,ax,mutate(msg,idx,"'"+names[idx]+"' depends on axioms: []"),names)
 count+=no(validate,ax,mutate(mutate(msg,idx,msg[other]['data']),other,msg[idx]['data']),names)
 count+=no(types,mutate(mutate(tc,0,tc[1]['data']),1,tc[0]['data']),must)
 revised=mutate(tc,0,tc[0]['data']+' → False')
 assert types(revised,must)!=t
 count+=1
 assert all(x in z for x in must)
 out={'theorems':sum(x['kind']=='theorem' for f in spec['modules'].values()for x in f['decls']),
     'explicit_declarations':len(z),'target_signatures':len(t),
     'axiom_counts':dict(Counter(', '.join(k) or 'none' for k in z.values())),
     'negative_controls':count,'contract_examples':sum(a.startswith('example ') for a in (L/'Contract.lean').read_text().splitlines())}
 with (where/'audit.json').open('x')as f:json.dump(out,f,indent=2)
 return out
if __name__=='__main__':
 assert __debug__
 print(freeze_or_check(Path(sys.argv[1]),'--freeze' in sys.argv))
