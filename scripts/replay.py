#!/usr/bin/env python3
"""Replay the project from the external dependencies only, rejecting omissions."""
import graphlib
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

def plan(root):
    files = [root / 'RegexRel.lean', *sorted((root / 'RegexRel').rglob('*.lean'))]
    deps = {}
    for f in files:
        name = '.'.join(f.relative_to(root).with_suffix('').parts)
        if name in deps:
            raise ValueError(f'duplicate module {name}')
        deps[name] = set(re.findall(
            r'^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z_0-9.]+)[ \t]*$',
            f.read_text(), re.M))
    project = {n: sorted(d.intersection(deps)) for n, d in deps.items()}
    external = sorted(set.union({'Init'}, *deps.values()).difference(deps))
    if any(n.startswith('RegexRel') for n in external):
        raise ValueError('project dependency missing')
    order = list(graphlib.TopologicalSorter(project).static_order())
    seen = set()
    todo = ['RegexRel.Audit']
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(project[name])
    if seen != set(deps):
        raise ValueError(f'unreachable modules {sorted(set(deps)-seen)}')
    return order, external

def main():
    root = Path.cwd()
    order, external = plan(root)
    out = root / '.lake/build/lib/lean'
    sp.run(['lake','env','lean','-o',out / 'RegexRel/Audit.olean','RegexRel/Audit.lean'],
           check=True, stdout=sp.DEVNULL)
    objects = {'.'.join(f.relative_to(out).with_suffix('').parts)
               for f in out.rglob('*.olean') if f.relative_to(out).parts[0].startswith('RegexRel')}
    if objects != set(order):
        raise ValueError(f'object/source mismatch {objects.symmetric_difference(order)}')
    with tempfile.TemporaryDirectory() as tmp:
        modules, deps = Path(tmp)/'project', Path(tmp)/'external'
        modules.write_text('\n'.join(order)+'\n')
        deps.write_text('\n'.join(external)+'\n')
        print(f'Replay plan covers {len(order)} project modules and {len(external)} external roots.',flush=True)
        sp.run(['lake','env','lean','-j1','-s65536','--run',Path(__file__).with_name('Kernel.lean'),
                deps, modules],check=True)
if __name__ == '__main__':
    main()
