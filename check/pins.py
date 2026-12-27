"""Generate local Lake search-path entries for pinned, prebuilt Mathlib without modifying it."""
from pathlib import Path
import os,sys,json
rt=Path(os.environ['RT'])
target=Path.cwd()
ready=json.load(open(rt/'ready.json'))
assert ready['mathlib']=='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'and ready['version']=='4.37.1'
assert (target/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.1'
blocks=['name = "maxsim"\nversion = "0.1.0"\ndefaultTargets = ["MaxSim"]\n\n[[lean_lib]]\nname = "MaxSim"']
for lib in sorted(ready['paths']):
    src=rt/'lib'/lib
    assert src.is_dir()
    name='prebuilt'+lib
    base=target/'.local'/name
    base.mkdir(exist_ok=True,parents=True)
    (base/'lakefile.toml').write_text(f'name = "{name}"\nleanLibDir = "{src}"\n')
    blocks.append(f'[[require]]\nname = "{name}"\npath = ".local/{name}"')
(target/'lakefile.toml').write_text('\n\n'.join(blocks)+'\n')
