"""Rebuild the proof's dependency closure using only Lean and prebuilt Mathlib."""
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'lean'
BUILD = ROOT / '.verify'
LIB = BUILD / 'lib'
LOG = BUILD / 'log'
LOG.mkdir(parents=True, exist_ok=True)
LIB.mkdir(exist_ok=True)
os.chdir(SRC)
os.environ['LEAN_PATH'] = os.pathsep.join([str(LIB), os.environ['LEAN_PATH']])
jobs = max(1, int(os.environ.get('JOBS', '4')))
start = time.monotonic()
version = subprocess.check_output(['lean', '--version'], text=True).strip()
print(version, flush=True)
if '4.33.1' not in version or '819816b2' not in version:
    raise SystemExit('Use the Lean release specified in lean-toolchain.')

def path(name):
    return Path(name.replace('.', '/') + '.lean')

imports = re.compile(r'(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z0-9_.]+)')
external = {'Lean', 'Std', 'Init', 'Mathlib', 'Batteries'}
deps = {}
def visit(name):
    if name in deps:
        return
    text = path(name).read_text(encoding='utf-8')
    deps[name] = {m for m in imports.findall(text) if m.split('.')[0] not in external}
    for dep in deps[name]:
        visit(dep)

targets = sys.argv[1:] or ['Triangular']
for target in targets:
    visit(target)

def compile_module(name):
    src = path(name)
    obj = LIB / src.with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    log = LOG / (name + '.log')
    with log.open('wb') as output:
        p = subprocess.run(['lean', '-j2', '-o', str(obj), str(src)],
                           stdout=output, stderr=subprocess.STDOUT)
    if p.returncode:
        print(log.read_text(encoding='utf-8', errors='replace')[-1800:], file=sys.stderr)
        raise RuntimeError('Compilation failed: ' + name)
    return hashlib.sha256(src.read_bytes()).hexdigest()

def available_gib():
    # On Linux leave space for other processes if possible.
    try:
        line = next(s for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:'))
        return int(line.split()[1]) / 2**20
    except (OSError, StopIteration):
        return 64

done, active, pending = {}, {}, set(deps)
with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    while pending or active:
        limit = min(jobs, max(1, int((available_gib() - 5) / 2)))
        ready = sorted((m for m in pending if deps[m] <= done.keys()),
                       key=lambda m: (m != 'Triangular.Finite90000', m))
        for m in ready[:max(0, limit - len(active))]:
            pending.remove(m)
            active[pool.submit(compile_module, m)] = m
        if not active:
            raise RuntimeError('Dependency cycle')
        completed, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
        for future in completed:
            m = active.pop(future)
            done[m] = future.result()
            if len(done) % 50 == 0 or m in targets:
                print(f'{len(done)}/{len(deps)}  {m}', flush=True)
for name in targets:
    print((LOG / (name + '.log')).read_text(encoding='utf-8'), end='')
if 'Triangular' in targets:
    output = (LOG / 'Triangular.log').read_text(encoding='utf-8')
    for t in ['classification', 'solution']:
        match = re.search(r"'Triangular\." + t + r"' depends on axioms: \[([^]]*)\]", output)
        if not match or set(match.group(1).split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'}:
            raise RuntimeError('Unexpected axiom audit for ' + t)
(BUILD / 'compiled.json').write_text(json.dumps(done, indent=2, sort_keys=True) + '\n')
print(f'Checked {len(done)} modules in {time.monotonic() - start:.1f} seconds.')
