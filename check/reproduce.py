"""Local replay from an unpacked source tree. Requires CPython >=3.11.
No downloads unless the explicit network installation instructions were used before this step.
"""
from pathlib import Path
import os,sys,time,shutil,subprocess,json,hashlib,argparse,re
assert __debug__, 'Do not disable assertions'
sys.path.insert(0,str(Path(__file__).resolve().parent))
from plan import HOME,L,check,plan,sha
from audit import freeze_or_check
def verify():
 p=argparse.ArgumentParser()
 p.add_argument('--runtime',type=Path,help='Optional pinned prebuilt runtime, offline mode')
 p.add_argument('--fresh',action='store_true',help='Also replay the whole imported environment')
 p.add_argument('--keep-built',action='store_true',help='Permit reuse of a local project build')
 opt=p.parse_args()
 if not opt.keep_built:assert not list((L/'.lake/build').rglob('*.olean')), 'start from an unbuilt copy'
 dest=HOME/'verification'
 dest.mkdir(exist_ok=False)
 tic=time.monotonic()
 config=json.loads((check/'manifest.json').read_text())
 assert config==plan()
 thread=os.environ.get('LEAN_NUM_THREADS','1')
 env=dict(os.environ,LEAN_NUM_THREADS=thread,PYTHONDONTWRITEBYTECODE='1')
 for name in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_SERVER_LEAN_PATH',
              'LAKE_ARTIFACT_CACHE','LAKE_CACHE_DIR','LAKE_RESTORE_ARTIFACTS','LEAN_GITHASH']:
    env.pop(name,None)
 times={}
 def run(log,*args,stdout=None):
    t=time.monotonic()
    print('checking',log,flush=True)
    path=dest/log
    with path.open('xb')as f:
        pr=subprocess.run(args,env=env,cwd=L,stdout=f if stdout is None else stdout,stderr=f)
    times[log]=round(time.monotonic()-t,4)
    if pr.returncode:
        print(log,pr.returncode,path.read_text(errors='replace')[-1375:],file=sys.stderr)
        raise RuntimeError(log)
    return path.read_text()
 if opt.runtime:
    rt=opt.runtime.resolve(strict=True)
    env.update(RT=str(rt),PATH=str(rt/'sdk/bin')+os.pathsep+env['PATH'])
    ready=json.loads((rt/'ready.json').read_text())
    assert ready['version']=='4.37.1' and ready['mathlib']=='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
    for name in ['lean','leanchecker','lake']:
        key='sdk/bin/'+name
        assert sha(rt/key)==ready['fingerprints'][key]
    assert not (L/'.local').exists() and not(L/'lake-manifest.json').exists()
    run('offline.log',sys.executable,'-IB',str(check/'pins.py'))
    run('paths.log','lake','update')
 else:
    assert (L/'lake-manifest.json').exists(),'install the pinned dependencies first'
    manifest=json.loads((L/'lake-manifest.json').read_text())
    assert any(x['name']=='mathlib' and x['rev']=='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
        for x in manifest['packages'])
 version=run('version.txt','lake','env','lean','--version').strip()
 assert 'version 4.37.1,' in version and '6be762c4573d467cf3159beda61a8e74cc269a36' in version
 modules=config['modules']
 log=run('build.log','lake','-v','build','MaxSim')
 assert 'Build completed successfully'in log
 assert not re.search(r'warning: MaxSim[/.:]|error: MaxSim[/.:]|declaration uses .sorry.',log)
 assert config==plan()
 def path(k):
    return L/'.lake/build/lib/lean'/Path(k.replace('.','/')+'.olean')
 live={}
 built=set(re.findall(r'\] Built (MaxSim(?:\.[A-Za-z]+)*)\b',log))
 if not opt.keep_built:assert built==set(modules),(built,set(modules)-built)
 for mod,spec in modules.items():
    src=L/spec['path']
    outpath=path(mod)
    assert outpath.is_file()and src.is_file()
    # The trace contains absolute input and output paths.
    assert any(str(src) in line and str(outpath) in line and ' -o 'in line
               for line in log.splitlines()),mod
    assert sha(src)==spec['hash']
    live[mod]={'source':spec['path'],'source_sha256':sha(src),'object_sha256':sha(outpath)}
 assert {p.relative_to(L/'.lake/build/lib/lean').as_posix()for p in
     (L/'.lake/build/lib/lean').rglob('*.olean')}=={m.replace('.','/')+'.olean' for m in modules}
 (dest/'receipts.json').write_text(json.dumps(live,indent=1))
 run('no-build.log','lake','--no-build','build','MaxSim')
 e=run('contract.log','lake','env','lean','-j1','--json','Contract.lean')
 assert not e.strip(), e[:300]
 run('axioms.jsonl','lake','env','lean','-j1','--json','../check/Axioms.lean')
 run('types.jsonl','lake','env','lean','-j1','--json','../check/Types.lean')
 audit=freeze_or_check(dest)
 run('inputs.json',sys.executable,'-IB',str(check/'packets.py'))
 run('outputs.json','lake','env','lean','-j1','--run','Emit.lean',str(dest/'inputs.json'))
 out=run('packets.json',sys.executable,'-IB',str(check/'packets.py'),str(dest/'outputs.json'))
 assert json.loads(out)==json.loads((HOME/'results/packets.json').read_bytes())
 circle=run('circle.json',sys.executable,'-IB',str(check/'circle.py'),str(dest/'outputs.json'))
 assert json.loads(circle)==json.loads((HOME/'results/circle.json').read_bytes())
 neg=run('negative.json',sys.executable,'-IB',str(check/'negative_audit.py'))
 assert json.loads(neg)==json.loads((HOME/'results/negative.json').read_bytes())
 # New rounds. Regenerate the 5D stress inputs in Lean before running the
 # independent interval DP. The 4D program also computes the order and wiring.
 five=run('extras5.json','lake','env','lean','-j1','--run','Emit.lean',str(check/'five-samples.json'))
 assert [z['five'] for z in json.loads(five)]==json.loads((check/'five-vectors.json').read_bytes())
 opt5=json.loads(run('opt5.json',sys.executable,'-IB',str(check/'five.py')))
 assert opt5==json.loads((HOME/'results/opt5.json').read_bytes())
 run('extras4.json','lake','env','lean','-j1','--run','EmitFour.lean',str(check/'four-samples.json'))
 opt4=json.loads(run('opt4.json',sys.executable,'-IB',str(check/'four.py'),str(dest/'extras4.json')))
 assert opt4==json.loads((HOME/'results/opt4.json').read_bytes())
 for mod in modules:assert live[mod]['object_sha256']==sha(path(mod))
 replay=run('modules.log','lake','env','leanchecker','-v','MaxSim')
 names=[line.strip().split()[-1] for line in replay.splitlines()if line.startswith('replaying ')]
 assert sorted(names)==sorted(modules)
 if opt.fresh:
    fresh=run('fresh.log','lake','env','leanchecker','-v','--fresh','MaxSim')
    assert [s for s in fresh.splitlines()if s.startswith('replaying ')]==['replaying MaxSim with --fresh']
 for mod in modules:assert live[mod]['object_sha256']==sha(path(mod))
 assert plan()==config
 result={'ok':True,'version':version,'mathlib':'58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf',
    'fresh_kernel':opt.fresh,'modules':len(names),'local_source_rebuild':not opt.keep_built,
    'audit':audit,'four':opt4['totals'],'five_resets':sum(z['resets'] for z in opt5['results']),
    'packets':json.loads(out),'circle':json.loads(circle),'time_s':round(time.monotonic()-tic,3),'steps_s':times}
 with (dest/'verified.json').open('x')as f:json.dump(result,f,indent=2)
 print(json.dumps(result),flush=True)
if __name__=='__main__':verify()
