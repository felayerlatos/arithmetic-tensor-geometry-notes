"""Offline replay. The numerical checks do not prove the analytic reductions."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PY = [sys.executable, '-X', 'utf8', '-I', '-B']
SRC = ROOT / 'replay'
EVIDENCE = ROOT / 'evidence'


def need(test, reason):
    if not test:
        raise ValueError(reason)


def hashes():
    pairs = (ROOT/'SHA256SUMS').read_text(encoding='ascii').splitlines()
    for line in pairs:
        digest, name = line.split('  ', 1)
        path = (ROOT / name).resolve()
        need(path.is_file() and ROOT in path.parents, 'Missing file: ' + name)
        need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'Changed file: ' + name)
    print('SHA-256 OK:', len(pairs), 'files', flush=True)


def logs():
    sys.path.insert(0, str(SRC))
    from envelope_check import verify, read
    r = verify(read(EVIDENCE/'BudgetHull.json'), read(EVIDENCE/'probe-budget.json'))
    need(r['value'] == '68/3', 'Wrong interpolated optimum')
    print('Menu: scaled score 68/3; divide by 35 to get 68/105.', flush=True)
    subprocess.run([*PY, 'orbit_test.py'], cwd=SRC, check=True)
    subprocess.run([*PY, 'orbit_cli.py', '--audit', '--match', ROOT/'proofs/FiveProbes.lean'],
                   cwd=SRC, check=True)
    subprocess.run([*PY, 'orbit_cli.py', '686', '--load', EVIDENCE/'model686.json',
                    '--at','10000000000000000000000','3','-2'], cwd=SRC, check=True)
    for generator, checker, receipt in [
        ('probe_random', 'probe_check', 'probes'),
        ('envelope_run', 'envelope_check', 'cuts'),
        ('transfer_case', 'transfer_case_check', 'witnesses'),
        ('transfer_seven', 'transfer_seven_check', 'seven')
    ]:
        with tempfile.TemporaryDirectory(prefix='math-replay-') as d:
            subprocess.run(['node', generator+'.cjs', d], cwd=SRC, check=True)
            subprocess.run([*PY, checker+'.py', d], cwd=SRC, check=True)
            new = json.loads((Path(d)/'check.json').read_bytes())
            old = json.loads((EVIDENCE/(receipt+'.json')).read_bytes())
            need(new == old and new.get('ok') is True, 'Receipt mismatch: '+receipt)
    print('Finite checks and receipts agree. This step did not run Lean.', flush=True)


def lean(one):
    import re
    version = subprocess.check_output(['lean','--version'],encoding='utf8')
    print(version.strip(), flush=True)
    need('version 4.33.1,' in version, 'Use Lean 4.33.1 with the Mathlib revision in README.md.')
    paths = sorted((ROOT/'proofs').glob('*.lean'))
    if one != 'all':
        paths = [p for p in paths if one == p.stem]
        need(len(paths) == 1, 'Use a Lean file stem, e.g. --lean FiveProbes')
    for p in paths:
        print('Checking', p.name, p.stat().st_size, 'bytes', flush=True)
        with tempfile.TemporaryDirectory(prefix='math-lean-') as d:
            (Path(d)/p.name).write_bytes(p.read_bytes())
            r = subprocess.run(['lean','-j2','-s','32768','-DwarningAsError=true',p.name],
                                cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = r.stdout.decode('utf8','replace')
        if r.returncode or 'warning:' in out or 'error:' in out:
            print(out)
            raise ValueError('Compilation failed: '+p.name)
        lines = re.findall(r"'RouteContract' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)",out)
        need(len(lines) == 1, 'Missing axiom check: '+p.name)
        if '[' in lines[0]:
            ax = set(lines[0].split('[')[1].rstrip(']').split(', '))
            need(ax <= {'propext','Classical.choice','Quot.sound'}, 'Unexpected axiom: '+p.name)
        print(lines[0],flush=True)
    print('Lean OK:',len(paths),'separate files. This is not a proof of entire analytic papers.')


def main():
    p = argparse.ArgumentParser(description='Check files, then replay the chosen evidence.')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--files',action='store_true',help='Verify SHA-256 only')
    mode.add_argument('--lean',nargs='?',const='all',metavar='FILE_STEM',help='Compile one or all independent Lean files')
    mode.add_argument('--grid',type=Path,help='Verify a downloaded grid against its embedded problem')
    a = p.parse_args()
    hashes()
    if a.files:
        return
    if a.lean is not None:
        lean(a.lean)
    elif a.grid is not None:
        sys.path.insert(0, str(SRC))
        from envelope_check import read,verify
        print(verify(read(a.grid)))
    else:
        logs()


if __name__ == '__main__':
    main()
