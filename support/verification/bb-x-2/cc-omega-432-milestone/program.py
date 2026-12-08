"""Check the fixed source terms, recompile them to SK and derive the evaluator input.

The head, next and extend operators implement the Church-pair environment.
The eight BB20 parser instructions operate in the receiver described in README.md.
"""
from hashlib import sha256

from syntax import (K, abstract, app, apply, beta_normal, denote, iterate, lam, numeral,
                    parse_bits, read_named, receiver_input, replace, tree)


def digest(bits):
    return sha256(bits.encode('ascii')).hexdigest()


def compile_fragment(term, ops):
    def compile_open(node):
        if type(node) is int:
            return iterate(ops['next'], node, ops['head'])
        if isinstance(node, str):
            return app('K', node)
        if len(node) == 1:
            return app(ops['extend'], compile_open(node[0]))
        return apply('S', compile_open(node[0]), compile_open(node[1]))

    return app(compile_open(term), 'K')


def standard_blc(term):
    if type(term) is int:
        return '1' * (term + 1) + '0'
    if len(term) == 1:
        return '00' + standard_blc(term[0])
    return '01' + standard_blc(term[0]) + standard_blc(term[1])


def source_tape(named, worker_bits, numeral_bits, operators):
    assert len(worker_bits) == 1684
    assert digest(worker_bits) == '264bc259dbce8ddba7c2d89811e50a67071df0148408fd44ee9ef09c4c63b127'
    assert len(numeral_bits) == 1720
    assert digest(numeral_bits) == '3003dc8ca5a9c1741a1bbf997023af483076088f98614b7c2ae8e7eb91d183d1'
    worker = parse_bits(worker_bits, variables_start_at_zero=True)
    # Compile (λa. a a a worker a) two, placing the closed worker under the binder.
    driver = app(lam(apply(0, 0, 0, worker, 0)), numeral(2))
    assert standard_blc(driver) == numeral_bits and parse_bits(numeral_bits) == driver
    raw = read_named(named)

    m = lam(app(0, 0))
    half = lam(app(1, app(0, 0)))
    forms = {lam(app(half, half)): 'Y', lam(app(m, half)): 'Y'}
    assert beta_normal(app(m, 'h')) == app('h', 'h')
    protected = []
    for term in (raw, worker):
        counts = {}
        protected.append(abstract(term, forms, counts))
        assert counts == {'Y': 1}
    assert beta_normal(protected[0]) == beta_normal(protected[1])
    for depth, leaves in enumerate((0, 1, 10, 222)):
        spine = iterate('f', leaves, 'x')
        for term in (raw, worker):
            assert beta_normal(apply(term, numeral(depth), 'f', 'x')) == spine

    counts = {}
    open_driver = abstract(driver, {worker: 'D'}, counts)
    assert counts == {'D': 1} and replace(open_driver, 'D', worker) == driver
    assert beta_normal(open_driver) == iterate('D', 16, numeral(2))
    counts = {}
    open_worker = abstract(worker, {m: 'M'}, counts)
    assert counts.get('M', 0) and replace(open_worker, 'M', m) == worker

    # The environment stores a variable and the preceding environment as a Church pair.
    tail = lam(app(0, lam(lam(0))))
    definitions = {'head': lam(app(0, K)),
                   'next': lam(lam(app(1, app(tail, 0)))),
                   'extend': lam(lam(lam(app(2, lam(apply(0, 1, 2))))))}
    assert definitions.keys() == operators.keys()
    ops = {name: tree(operators[name], ('S', 'K')) for name in operators}
    for name, definition in definitions.items():
        assert beta_normal(denote(ops[name])) == beta_normal(definition)

    fragments = {'M': m, 'D': open_worker, 'driver': open_driver}
    programs = {name: compile_fragment(term, ops) for name, term in fragments.items()}
    for name, program in programs.items():
        assert beta_normal(denote(program)) == beta_normal(fragments[name])
    closed = replace(replace(programs['driver'], 'D', programs['D']), 'M', programs['M'])
    word, bits = receiver_input(closed)
    assert len(word) == 110986 and len(bits) == 221972
    assert digest(word) == 'b9ac0e616e44ff5eef07de4d848d4c25b7e225f8a575c5340469ebc95ac2e8d5'
    assert digest(bits) == '335351db57db52eeff1bae5ab9b2714034fec322ca5d675832c3bbd3bd937a97'
    return word, bits
