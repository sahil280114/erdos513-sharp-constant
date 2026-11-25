#!/usr/bin/env python3
"""Generate the Section12 weight/first-angular-derivative certificates.

This untrusted generator preserves the original 2050-node graph and appends
16 arithmetic nodes. Lean checks every node enclosure, every leaf and the
complete parameter cover. The emitted graph reuses the original graph as an
actual prefix, rather than duplicating or changing its instructions.
"""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import inspect
import json
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'lean/Erdos513/Certificates'
DATA = ROOT / 'data/spectral_weight'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    g = load('base_spectral_generator', ROOT/'scripts/certificates/generate_spectral_dag.py')
    emit = load('base_spectral_emitter', ROOT/'scripts/certificates/emit_spectral_lean.py')
    original = json.loads((ROOT/'data/spectral/graph.json').read_text())
    gr = g.Graph()
    gr.nodes = original['nodes'].copy()
    gr.cache = {(n['op'], *n['args']): i for i, n in enumerate(gr.nodes)}
    gr.input_names = original['input_names'].copy()
    gr.witness_count = original['witness_count']

    def z(a, b):
        return g.C(g.R(gr, a), g.R(gr, b))

    g0 = (z(506, 508).conj()*z(1159, 1161)*2).re
    g1 = (z(1537, 1539).conj()*z(1834, 1836)*2).re
    hp = z(1541, 1543)
    outputs = [g0, -g1, (-g1)*F(18, 25)-g0*F(7, 25),
               g0*F(3, 10)-(-g1)*F(7, 10), F(36, 25)-hp.norm2()]
    graph = dict(original, nodes=gr.nodes, outputs=[x.id for x in outputs],
                 witness_count=gr.witness_count,
                 scope='Weight and angular derivative tests at frequency X=1.')
    assert len(graph['nodes']) == 2066 and gr.witness_count == 13
    assert graph['nodes'][:2050] == original['nodes']

    todo = [(F(633, 1000), F(643, 1000), 0, '')]
    leaves = []
    while todo:
        lo, hi, depth, path = todo.pop()
        result = g.eval_graph(graph, (F(1), F(1)), (lo, hi))
        if result['minimum_lower'] > 0:
            leaves.append(dict(x=['1', '1'], y=[str(lo), str(hi)], depth=depth,
                               path=path, **result))
        else:
            if depth >= 12:
                raise RuntimeError('Weight cover depth exhausted')
            mid = (lo+hi)/2
            todo.extend([(mid, hi, depth+1, path+'Y1'), (lo, mid, depth+1, path+'Y0')])
    assert len(leaves) == 5
    cover = dict(scale_exponent=60, leaf_count=len(leaves), leaves=leaves)
    DATA.mkdir(exist_ok=True)
    (DATA/'graph.json').write_text(json.dumps(graph, indent=2)+'\n')
    (DATA/'cover.json').write_text(json.dumps(cover, indent=2)+'\n')

    # Reuse the already established data/check emitter with the exact new
    # dimensions. This emits proof claims, not trusted acceptance assertions.
    with tempfile.TemporaryDirectory(prefix='spectral_weight_') as tmp:
        ns = emit.__dict__.copy()
        ns.update(OUT=Path(tmp), GRAPH=graph, COVER=cover,
                  NS='Erdos513.Certificates.SpectralWeight')
        for name in ['emit_data', 'emit_checks', 'emit_cover', 'emit_aggregate']:
            source = inspect.getsource(getattr(emit, name))
            source = source.replace('2050', '2066').replace('42', '5')
            source = source.replace('range(41)', 'range(4)').replace('values41', 'values04')
            source = source.replace('xlo : -1 ≤ env 2', 'xlo : 1 ≤ env 2')
            source = source.replace('(hx : -1 ≤ X ∧ X ≤ 1)', '(hx : 1 ≤ X ∧ X ≤ 1)')
            source = source.replace('(Fraction(-1), Fraction(1))', '(Fraction(1), Fraction(1))')
            exec(source, ns)
            ns[name]()
        for src in Path(tmp).glob('*.lean'):
            text = src.read_text()
            text = text.replace('namespace Erdos513.Certificates.Spectral\n',
                                'namespace Erdos513.Certificates.SpectralWeight\n')
            for old, new in [('SpectralData', 'SpectralWeightData'),
                             ('SpectralLeaf', 'SpectralWeightLeaf'),
                             ('SpectralCover', 'SpectralWeightCover')]:
                text = text.replace(old, new)
            text = text.replace('six_finite_tests_positive', 'five_finite_tests_positive')
            text = text.replace('scripts/certificates/emit_spectral_lean.py',
                                'scripts/certificates/generate_spectral_weight.py')
            target = src.name.replace('Spectral', 'SpectralWeight', 1)
            if target == 'SpectralWeightData.lean':
                text = text.replace('import Erdos513.Certificates.IntervalAnnotatedDAG',
                                    'import Erdos513.Certificates.SpectralData')
                start = text.index('def graphTable :')
                stop = text.index('theorem graph_size :')
                nodes = []
                for node in graph['nodes'][2050:]:
                    args = node['args'] + ([node['witness']] if 'witness' in node else [])
                    nodes.append('(some (.'+node['op']+' '+
                                 ' '.join(emit.integer(a) for a in args)+'))')
                prefix = ('def extensionTable : Annotated.Table (Option Instr) :=\n'+
                          emit.balanced_table(nodes)+'\n\n'+
                          'def graph : Annotated.Graph :=\n'+
                          '  ⟨2066, fun i => if i < 2050 then Spectral.graph.node i\n'+
                          '    else extensionTable.get none (i-2050)⟩\n\n')
                text = text[:start]+prefix+text[stop:]
            (OUT/target).write_text(text)
    print(json.dumps({'nodes': len(graph['nodes']), 'appended_nodes': 16,
                      'leaves': len(leaves), 'max_depth': max(x['depth'] for x in leaves),
                      'minimum_lower': min(x['minimum_lower'] for x in leaves)/g.SCALE,
                      'outputs': graph['outputs']}, indent=2))


if __name__ == '__main__':
    main()
