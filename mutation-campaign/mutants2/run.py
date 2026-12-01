#!/usr/bin/env python3
"""Regenerate/check exported code, or run native ABI regression fixtures."""
from pathlib import Path
import argparse, concurrent.futures, json, os, subprocess, tomllib

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('action', choices=['export', 'check', 'test'])
parser.add_argument('--package', type=Path, default=Path(__file__).resolve().parents[2])
parser.add_argument('--logs', type=Path, default=Path(__file__).resolve().parents[2]/'../../../../mutants2/logs')
parser.add_argument('--jobs', type=int, default=4)
parser.add_argument('--only', nargs='*')
a = parser.parse_args()
P = a.package.resolve()
a.logs.mkdir(parents=True, exist_ok=True)
names = sorted(p.stem for p in (P/'mutation-campaign/mutants2').glob('*.patch'))
if a.only:
    unknown = set(a.only) - set(names)
    if unknown:
        parser.error(f'unknown mutants: {unknown}')
    names = [n for n in names if n in a.only]

def run(name):
    directory = P/'Mutants'/name
    cfg = tomllib.loads((directory/'translation.toml').read_text())
    crate = (directory/cfg['crate_dir']).resolve()
    env = dict(os.environ)
    if a.action == 'test':
        # Same deterministic target codegen flags as rust-obj2lean.
        flags = ['-C', 'codegen-units=1', '-C', 'relocation-model=static',
                 '-C', 'target-cpu=generic', '-C', 'no-vectorize-slp', '-C', 'no-vectorize-loops']
        env['RUSTFLAGS'] = ' '.join(flags + cfg.get('rustflags', []))
        env.pop('CARGO_ENCODED_RUSTFLAGS', None)
        env.update(CARGO_PROFILE_RELEASE_CODEGEN_UNITS='1', CARGO_PROFILE_RELEASE_PANIC='abort',
                   CARGO_PROFILE_RELEASE_LTO='off')
        cmd = ['cargo', '+1.98.1', 'test', '--release', '--locked', '--target',
               cfg['target'], '--test', 'mutant']
        cwd = crate
    else:
        cmd = [str(P/'../../tools/target/release/rust-obj2lean'),
               '--config', str(directory/'translation.toml'), '--out-dir', str(directory),
               '--module-prefix', f'CaseStudies.AlloyRlp.Mutants.{name}.Generated']
        if a.action == 'check':
            cmd.append('--check')
        cwd = P
    logfile = a.logs/f'{a.action}-{name}.log'
    with logfile.open('w') as output:
        result = subprocess.run(cmd, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT)
    return name, result.returncode, str(logfile)

results = []
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
    for name, code, log in pool.map(run, names):
        print(f'{name}: {"PASS" if code == 0 else "FAIL"} ({log})', flush=True)
        results.append(dict(mutant=name, exit_code=code, log=log))
(a.logs/f'{a.action}-results.json').write_text(json.dumps(results, indent=2)+'\n')
raise SystemExit(any(r['exit_code'] for r in results))
