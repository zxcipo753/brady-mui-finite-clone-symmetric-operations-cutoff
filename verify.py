"""Finite checks for the domain-size cutoff proof. Python 3.9+, no inputs.

The manuscript gives the general proof. No finite loop here is used to
extrapolate in the size of an algebra or in the arity of a term.
"""

from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are active")


def iterate(f, k, x):
    for _ in range(k):
        x = f(x)
    return x


def componentwise(f, *rows):
    return tuple(f(*column) for column in zip(*rows))


def check_reduction_and_tables():
    # A tail leading to a 2-cycle. The diagonal of s_j is u.
    u = (1, 2, 1, 0)
    domain = tuple(range(4))
    e = tuple(iterate(u.__getitem__, factorial(4), i) for i in domain)
    assert set(e) == {1, 2} and all(e[e[i]] == e[i] for i in domain)

    def restricted_binary(x, y):
        return e[u[min(x, y)]]

    # Its diagonal interchanges 1 and 2, so the square of the diagonal
    # is the identity. Postcompose by that interchange and lift.
    def normalized(x, y):
        a = restricted_binary(x, y)
        return restricted_binary(a, a)

    for x in product(domain, repeat=5):
        z = e[x[0]]
        for a in x[1:]:
            z = normalized(z, e[a])
        assert z == min(e[a] for a in x)

    # A permutation of order three on every diagonal.
    for j in range(1, 4):
        for x in product(range(3), repeat=j):
            assert iterate(lambda a: (a + 1) % 3, 2, (min(x) + 1) % 3) == min(x)

    # Equal supports need not give equal symmetric outputs.
    assert sorted((0, 0, 1))[1] != sorted((0, 1, 1))[1]

    # Generate all term columns for the two-element meet at arity four.
    # Check the column action on all rows, including tuples with ties.
    xs = tuple(product(range(2), repeat=4))
    columns = {tuple(row[i] for row in xs) for i in range(4)}
    assert len(columns) == 4
    while True:
        larger = columns | {componentwise(min, a, b) for a in columns for b in columns}
        if larger == columns:
            break
        columns = larger
    assert len(columns) == 15
    fixed = set(columns)
    for g in permutations(range(4)):
        reindex = tuple(xs.index(tuple(row[i] for i in g)) for row in xs)
        moved = {t: tuple(t[i] for i in reindex) for t in columns}
        assert set(moved.values()) == columns
        fixed &= {t for t in columns if moved[t] == t}
    assert fixed == {tuple(map(min, xs))}

    # A simultaneous F/H stall on three points with a surviving symmetric term.
    def minority(a):
        values = set(a)
        if len(values) == 2:
            return next(x for x in values if a.count(x) == 1)
        return min(a)

    def update(a, use_h):
        return tuple(minority(tuple(min(x, y) if use_h else y
                                    for j, y in enumerate(a) if j != i))
                     for i, x in enumerate(a))

    trap = (0, 0, 1, 1)
    assert update(trap, True) == update(trap, False) == trap
    for row in product(range(3), repeat=4):
        assert min(min(row[0], row[1]), min(row[2], row[3])) == min(row)
    print("Reduction, exact columns and simultaneous F/H stall: passed")


def check_pilot():
    # This implementation computes the robust transitions by varying only
    # the hole labels that are actually read at a state.
    points = tuple(range(5))
    base = (0, 0, 1, 2, 3, 4)
    holes = {base[:i] + base[i+1:]: x for i, x in enumerate(base)}
    rows = tuple(combinations_with_replacement(points, 6))
    assert len(holes) == 5 and len(rows) == 210
    nonconstant = frozenset(x for x in rows if x[0] != x[-1])

    def b(x, y):
        return x if (x-y) % 5 in (0, 1, 2) else y

    assert all(b(x, y) == b(y, x) for x, y in product(points, repeat=2))
    assert b(b(0, 1), 3) != b(0, b(1, 3))

    def mode(row):
        return max(points, key=row.count)

    def form(row, move):
        code = []
        for i, x in enumerate(row):
            other = tuple(sorted(b(x, y) if move == "H" else y
                                 for j, y in enumerate(row) if i != j))
            code.append(5 + holes[other] if other in holes else mode(other))
        return tuple(code)

    def evaluate(code, values):
        return tuple(sorted(values[i] for i in code))

    forms = {m: {r: form(r, m) for r in rows} for m in "FH"}
    moves = {}
    for move in "FH":
        moves[move] = {}
        for r, code in forms[move].items():
            used = sorted(set(code) - set(points))
            possible = set()
            for choices in product(points, repeat=len(used)):
                env = dict(enumerate(points))
                env.update(zip(used, choices))
                possible.add(evaluate(code, env))
            moves[move][r] = possible
            if r not in nonconstant:
                assert possible == {r}

    queue = deque([(nonconstant, "")])
    seen = {nonconstant}
    word = None
    while queue:
        live, prefix = queue.popleft()
        if not live:
            word = prefix
            break
        for move in "FH":
            after = frozenset(y for r in live for y in moves[move][r] if y in nonconstant)
            if after not in seen:
                seen.add(after)
                queue.append((after, prefix + move))
    assert word == "HFFF"

    checked = 0
    observed = {m: {r: set() for r in rows} for m in "FH"}
    for table in product(points, repeat=5):
        values = points + table
        bundle = {}
        for m in "FH":
            bundle[m] = {r: evaluate(code, values) for r, code in forms[m].items()}
            for r, out in bundle[m].items():
                observed[m][r].add(out)
        for r in rows:
            cur = r
            for m in word:
                cur = bundle[m][cur]
            assert cur[0] == cur[-1]
            checked += 1
    assert observed == moves and checked == 656250

    # A separately coded ordered replay, with the missing value returned.
    def step(row, move):
        result = []
        for i, x in enumerate(row):
            vals = row[:i] + row[i+1:]
            if move == "H":
                vals = tuple(y if (y-x) % 5 in (1, 2) else x for y in vals)
            counts = Counter(vals)
            diff = Counter(base) - counts
            if sum(diff.values()) == 1:
                result.append(next(iter(diff)))
            else:
                result.append(min(x for x in counts if counts[x] == max(counts.values())))
        return tuple(result)

    assert step(base, "F") == base and step(base, "H") == (0, 0, 1, 2, 0, 0)
    images = {}
    count = 0
    for row in product(points, repeat=6):
        cur = row
        for m in word:
            cur = step(cur, m)
        assert len(set(cur)) == 1
        assert images.setdefault(tuple(sorted(row)), cur[0]) == cur[0]
        count += 1
    assert count == 15625 and len(images) == 210
    assert all(images[(x,) * 6] == x for x in points)
    print("Pilot:", word, "3125 tables, 210 histograms,", checked, "pairs,", count, "ordered inputs")


def commutative_tables(n):
    off_diagonal = tuple(combinations(range(n), 2))
    for answers in product(range(n), repeat=len(off_diagonal)):
        t = [list(range(n)) for _ in range(n)]
        for (a, c), y in zip(off_diagonal, answers):
            t[a][c] = t[c][a] = y
        yield tuple(map(tuple, t))


def symmetric_relations(n, h):
    # Proper symmetric relations containing all repeated tuples, stored
    # by the nonempty set of unordered h-subsets that are missing.
    possible = list(combinations(range(n), h))
    for size in range(1, len(possible) + 1):
        for forbidden in combinations(possible, size):
            yield frozenset(forbidden)


def repeated_pair_witness(table, missing):
    # Assume S_h(R) = R. Exhibit two repeated rows whose product is missing.
    # For the first two positions both orders may be needed.
    def inside(row):
        return tuple(sorted(row)) not in missing

    def fails(left, right):
        assert len(set(left)) < len(left) and len(set(right)) < len(right)
        assert inside(left) and inside(right)
        return not inside(tuple(table[x][y] for x, y in zip(left, right)))

    f = min(missing)
    a, c, e = f[:3]
    tail = f[3:]
    u = table[a][c]
    for i in range(2, len(f)):
        if fails(f[:i] + (a,) + f[i+1:], f[:i] + (c,) + f[i+1:]):
            return True
    if inside((u, c, e) + tail):
        a, c = c, a
    g = (u, c, e) + tail
    assert not inside(g) and u == table[a][c]
    left = (c, c, e) + tail
    for right in [(e, c, e), (a, e, e), (a, c, c)]:
        if fails(left, right + tail):
            return True
    for i in range(3, len(f)):
        if fails(g[:i] + (c,) + g[i+1:], g[:i] + (e,) + g[i+1:]):
            return True
    return False


def check_amplification():
    # Check the replacement identities in the free commutative idempotent
    # binary operation, including tails and both choices of first position.
    def pair(a, b):
        return a if a == b else frozenset((a, b))

    for h in range(3, 13):
        for a, c in [(0, 1), (1, 0)]:
            e, tail = 2, tuple(range(3, h))
            f = (a, c, e) + tail
            u, v = pair(a, c), pair(c, e)
            g = (u, c, e) + tail
            q = (c, c, e) + tail
            cases = [(q, s + tail) for s in ((e, c, e), (a, e, e), (a, c, c))]
            for i in range(3, h):
                cases.append((g[:i] + (c,) + g[i+1:], g[:i] + (e,) + g[i+1:]))
            for i, (one, two) in enumerate(cases):
                assert len(set(one)) < h and len(set(two)) < h
                assert componentwise(pair, one, two) == g[:i] + (v,) + g[i+1:]
            for i in range(2, h):
                one, two = f[:i] + (a,) + f[i+1:], f[:i] + (c,) + f[i+1:]
                assert len(set(one)) < h and len(set(two)) < h
                assert componentwise(pair, one, two) == f[:i] + (u,) + f[i+1:]

    fixed = checked = increased = 0
    for n in (3, 4):
        for h in range(3, n+1):
            for missing in symmetric_relations(n, h):
                def admits(xs):
                    return any(all(tuple(sorted(sub + (y,))) not in missing
                                   for sub in combinations(xs, h-1))
                               for y in range(n))

                new_missing = {xs for xs in combinations(range(n), h) if not admits(xs)}
                assert new_missing <= missing
                if new_missing == missing:
                    fixed += 1
                    for table in commutative_tables(n):
                        assert repeated_pair_witness(table, missing)
                        checked += 1
                elif not new_missing:
                    center = set(range(n)) - {a for xs in missing for a in xs}
                    if not center:
                        # Find the first larger arity, then check all
                        # repeated inputs there by sorted multiplicity.
                        for k in range(h+1, n+1):
                            seqs = tuple(combinations_with_replacement(range(n), k))
                            if any(not admits(xs) for xs in seqs):
                                assert all(admits(xs) for xs in seqs if len(set(xs)) < k)
                                increased += 1
                                break
                        else:
                            raise AssertionError("empty center failed to raise arity")
    # Two triples sharing just a point. The first arity with no witness
    # for some tuple is five. This tests the increase for h > 2.
    forbidden = {(0, 1, 2), (2, 3, 4)}
    for k in (3, 4, 5):
        bad = set()
        for xs in combinations_with_replacement(range(5), k):
            if not any(all(tuple(sorted((a, c, y))) not in forbidden
                           for a, c in combinations(xs, 2)) for y in range(5)):
                bad.add(xs)
        assert bad == ({(0, 1, 2, 3, 4)} if k == 5 else set())
    increased += 1
    assert (fixed, checked, increased) == (13, 49179, 1)
    # A path with loops illustrates why a proper invariant center matters.
    path = {(i, j) for i, j in product(range(3), repeat=2) if abs(i-j) <= 1}
    assert all(componentwise(min, r, s) in path for r, s in product(path, repeat=2))
    assert {x for x in range(3) if all((x, y) in path for y in range(3))} == {1}
    # Reflexive 4-cycle: each pair has a common neighbor, each triple
    # also does, but all four together do not.
    ds = tuple(range(4))
    assert all(any(all((x-y) % 4 != 2 for x in xs) for y in ds)
               for xs in product(ds, repeat=3))
    assert not any(all((x-y) % 4 != 2 for x in ds) for y in ds)
    print("Replacement: symbolic arities 3..12,", fixed, "fixed relations,",
          checked, "explicit violations,", increased, "higher-arity cases")


def check_powers_and_affine():
    # All transformations up through five points, not just bijections.
    count = 0
    for d in range(1, 6):
        for t in product(range(d), repeat=d):
            f = t.__getitem__
            for a in range(d):
                z = iterate(f, d, a)
                assert iterate(f, factorial(d), z) == z
            count += 1
    assert count == 3413
    # Even one permutation can have order larger than its degree.
    perm = (1, 0, 3, 4, 2)
    assert next(k for k in range(1, 7) if all(
        iterate(perm.__getitem__, k, i) == i for i in range(5))) == 6

    # A control for omitting the prime arity 3. Compute the exact ternary
    # term closure for b(x,y)=-(x+y) modulo 3, including every projection.
    d = range(3)

    def b(x, y):
        return (-x-y) % 3

    xs = tuple(product(d, repeat=3))
    projections = {tuple(row[i] for row in xs) for i in d}
    mapping = {s: tuple(sum(a*t for a, t in zip(s, row)) % 3 for row in xs)
               for s in xs if sum(s) % 3 == 1}
    affine = set(mapping.values())
    assert len(affine) == 9 and projections <= affine
    assert all(componentwise(b, s, t) in affine for s, t in product(affine, repeat=2))
    reached = set(projections)
    while True:
        more = reached | {componentwise(b, s, t) for s, t in product(reached, repeat=2)}
        if more == reached:
            break
        reached = more
    assert reached == affine
    for col in reached:
        by_hist = {}
        for row, v in zip(xs, col):
            by_hist.setdefault(tuple(sorted(row)), set()).add(v)
        assert any(len(s) > 1 for s in by_hist.values())
    # For each split of the columns, equalities propagate in the remaining
    # arguments, and the missing prime equals the translation order.
    for col in reached:
        table = dict(zip(xs, col))
        for split in (1, 2):
            first = list(product(d, repeat=split))
            second = list(product(d, repeat=3-split))
            for x, y in product(second, repeat=2):
                assert len({table[p+x] == table[p+y] for p in first}) == 1
    order = factorial(3)
    for a, c in product(d, repeat=2):
        def w(z):
            return b(iterate(lambda x: b(x, c), order-1, z), a)
        assert all(w(z) == (z+c-a) % 3 for z in d)
        for k in range(1, 7):
            def power(x):
                return iterate(w, k, x)
            assert all(power(b(x, y)) == b(power(x), power(y)) for x, y in product(d, repeat=2))
            assert len({power(z) == z for z in d}) == 1
            assert (power(0) == 0) == (a == c or k % 3 == 0)
    print("Powers:", count, "unary maps, affine control: 9 closed ternary columns, none symmetric")


def kernel(points, fn):
    return {(x, y) for x, y in product(points, repeat=2) if fn(x) == fn(y)}


def all_subsets(points):
    for k in range(len(points) + 1):
        yield from combinations(points, k)


def closed_pairs(relation, b):
    return all((b(x, y), b(u, v)) in relation for (x, u), (y, v) in product(relation, repeat=2))


def check_congruences_and_mixing():
    # Without the ternary operation, distinct atoms can meet trivially
    # while one lies below the join of the other two.
    points = tuple(product(range(3), repeat=2))
    delta = {(x, x) for x in points}
    full = set(product(points, repeat=2))
    atoms = [kernel(points, f) for f in (lambda p: p[0], lambda p: p[1],
                                        lambda p: (p[0] - p[1]) % 3)]

    def mean(p, q):
        return tuple((-x-y) % 3 for x, y in zip(p, q))

    for atom in atoms:
        assert closed_pairs(atom, mean)
        # Applying mean with a common parameter moves each collapsed
        # line bijectively to every parallel line in turn.
        for x in points:
            line = {y for a, y in atom if a == x}
            assert len(line) == 3
            for z in points:
                target = {y for a, y in atom if a == z}
                assert any({mean(t, v) for t in line} == target for v in points)
    for first, second in combinations(atoms, 2):
        assert first & second == delta
        assert {(p, q) for p, r in first for s, q in second if s == r} == full
    # In a block of size three, identifying any two points and applying
    # the mean with one fixed point identifies the third as well.
    for x, y in full - delta:
        assert len({x, y, mean(x, y)}) == 3
    for i, atom in enumerate(atoms):
        for j, other in enumerate(atoms):
            if i != j:
                for x, y in atom:
                    for u, v in other:
                        if mean(u, x) == mean(u, y):
                            assert mean(v, x) == mean(v, y)

    # A nontrivial factor action. Its generator has order four, swaps
    # the two factors, and twists one by reversal.
    def b(x, y):
        return 1 if abs(x-y) == 2 else (0 if min(x, y) == 0 else max(x, y))

    def median(x, y, z):
        return sorted((x, y, z))[1]

    def pair_op(p, q):
        return componentwise(b, p, q)

    def g(p):
        return (2-p[1], p[0])

    assert all(iterate(g, 4, p) == p for p in points)
    assert all(g(pair_op(p, q)) == pair_op(g(p), g(q)) for p, q in full)
    assert all(g(componentwise(median, p, q, r)) == componentwise(median, g(p), g(q), g(r))
               for p, q, r in product(points, repeat=3))
    axes = (atoms[1], atoms[0])
    assert {(g(p), g(q)) for p, q in axes[0]} == axes[1]
    assert all(closed_pairs(axis, pair_op) for axis in axes)
    assert axes[0] & axes[1] == delta and axes[0] | axes[1] != full

    # Reconstruct every pair by one term from two congruence pairs and
    # make all four choices of parts in that same term.
    reached = set()
    for (p, q), (r, s) in product(*axes):
        x, y = pair_op(p, r), pair_op(q, s)
        reached.add((x, y))
        for i, j in product(range(2), repeat=2):
            assert pair_op((p, q)[i], (r, s)[j]) == ((x, y)[i][0], (x, y)[j][1])
    assert reached == full
    stabilizer = {i for i in range(4) if i % 2 == 0}
    fixed_classes = {x for x in range(3) if all(iterate(g, i, (x, 0))[0] == x for i in stabilizer)}
    assert fixed_classes == {1}
    assert {iterate(g, i, (1, 0))[1] for i in (1, 3)} == {1}
    assert {p for p in points if g(p) == p} == {(1, 1)}

    # Two ordered relations have disjoint sets of universal rows.
    # They are preserved by the same b and median. Exhaust the binary
    # term operations to exclude a proper binary absorbing subalgebra.
    domain = tuple(range(3))
    increasing = {(x, y) for x, y in product(domain, repeat=2) if x <= y}
    descending = {(y, x) for x, y in increasing}
    centers = []
    for relation in (increasing, descending):
        assert closed_pairs(relation, b)
        assert all(componentwise(median, r, s, t) in relation
                   for r, s, t in product(relation, repeat=3))
        centers.append({x for x in domain if all((x, y) in relation for y in domain)})
    assert centers == [{0}, {2}]
    binary = {tuple(p[i] for p in points) for i in range(2)}
    while True:
        larger = binary | {componentwise(b, s, t) for s, t in product(binary, repeat=2)}
        larger |= {componentwise(median, r, s, t) for r, s, t in product(binary, repeat=3)}
        if binary == larger:
            break
        binary = larger
    assert len(binary) == 5
    for subset in all_subsets(domain):
        if 0 < len(subset) < len(domain) and all(b(x, y) in subset for x, y in product(subset, repeat=2)):
            for term in binary:
                assert any(a not in subset and (x in subset or y in subset)
                           for (x, y), a in zip(points, term))
    print("Congruences: affine dependence, 81 mixed output pairs,",
          len(binary), "binary terms in the disjoint-center example")


def relation_catalog(n):
    vertices = range(n)
    for edges in all_subsets(tuple(combinations(vertices, 2))):
        if not edges or len(edges) == n*(n-1)//2:
            continue
        rel = {(x, x) for x in vertices} | set(edges) | {(y, x) for x, y in edges}
        transitive = all((x, z) in rel for x, y in rel for t, z in rel if y == t)
        yield rel, transitive


def unary_polynomials(table, ternary=None):
    n = len(table)
    ident = tuple(range(n))
    functions = {ident} | {(a,) * n for a in range(n)}
    while True:
        new = {tuple(table[x][y] for x, y in zip(p, q))
               for p, q in combinations_with_replacement(functions, 2)}
        if ternary:
            new.update(componentwise(ternary, p, q, r)
                       for p, q, r in combinations_with_replacement(functions, 3))
        if new <= functions:
            break
        functions |= new
    return functions


def check_minimal_images(table, proper_tolerances, ternary=None):
    # This function is used only for simple algebras.
    n = len(table)
    functions = unary_polynomials(table, ternary)
    rank = min(len(set(p)) for p in functions if len(set(p)) >= 2)
    cases = 0
    for p in functions:
        u = set(p)
        if len(u) != rank:
            continue
        a, c = sorted(u)[:2]
        q = next(q for q in functions if p[q[a]] != p[q[c]])
        cut = tuple(p[q[x]] for x in range(n))
        assert {cut[x] for x in u} == u
        e = tuple(iterate(cut.__getitem__, factorial(rank), x) for x in range(n))
        assert e in functions and set(e) == u and all(e[x] == x for x in u)
        star = {(x, y): e[table[x][y]] for x, y in product(u, repeat=2)}
        images = {y: {star[x, y] for x in u} for y in u}
        assert all(v == {x} or v == u for x, v in images.items())
        constants = {x for x, v in images.items() if v == {x}}
        assert len(constants) <= 1
        common = set(product(constants or u, u))
        for rel in proper_tolerances:
            reached = {a}
            for _ in range(n):
                reached |= {y for x, y in rel if x in reached and y in u}
            assert reached == u
            assert common <= rel
        cases += 1
    return cases


def check_small_algebras():
    total = simple = proper = tested_images = 0
    for n in (2, 3, 4):
        catalog = tuple(relation_catalog(n))
        for table in commutative_tables(n):
            total += 1
            tolerances = []
            for rel, transitive in catalog:
                if all((table[x][y], table[u][v]) in rel
                       for (x, u), (y, v) in combinations_with_replacement(rel, 2)):
                    if transitive:
                        break
                    tolerances.append(rel)
            else:
                simple += 1
                if tolerances:
                    proper += 1
                    common = set.intersection(*tolerances)
                    assert any(x != y for x, y in common)
                # Compute all minimal unary polynomials through size three
                # with the commutative operation as the sole generator.
                if n < 4:
                    tested_images += check_minimal_images(table, tolerances)
    assert (total, simple, proper, tested_images) == (4125, 1376, 0, 62)
    print("Binary algebras:", total, "tables,", simple, "simple,", proper,
          "simple with proper nontrivial tolerance,", tested_images, "minimal images")

    # A simple algebra in which the tolerance test is not vacuous.
    # Adding this ternary operation destroys both proper congruences of b
    # while preserving the path 0--1--2 with all loops.
    def flat(x, y):
        return x if x == y else 1

    def ternary(*args):
        if 0 in args and 2 in args:
            return 1
        return sorted(args)[1]

    table = tuple(tuple(flat(x, y) for y in range(3)) for x in range(3))
    tolerances = []
    for rel, transitive in relation_catalog(3):
        if closed_pairs(rel, flat) and all(componentwise(ternary, *inputs) in rel
                                           for inputs in product(rel, repeat=3)):
            assert not transitive
            tolerances.append(rel)
    assert tolerances == [{(x, y) for x, y in product(range(3), repeat=2) if abs(x-y) <= 1}]
    assert sum(1 for rel, transitive in relation_catalog(3)
               if transitive and closed_pairs(rel, flat)) == 2
    images = check_minimal_images(table, tolerances, ternary)
    assert images == 4
    print("Simple three-point algebra with a proper path tolerance:", images, "minimal images")


def check_fibers():
    # Exhaust all possible sets of distinct nonempty fibers over a
    # three-element quotient. The slice obstruction is checked directly.
    vertices = (0, 1, 2)
    subsets = tuple(frozenset(s) for s in all_subsets(vertices) if s)
    failure_count = 0
    for fibers in all_subsets(subsets):
        def has_lifts(row):
            return any(set(row) <= cell for cell in fibers)
        if all(has_lifts(pair) for pair in product(vertices, repeat=2)) and not has_lifts(vertices):
            failure_count += 1
            for a in vertices:
                slice_rel = {(x, y) for x, y in product(vertices, repeat=2) if has_lifts((a, x, y))}
                assert len(slice_rel) == 7
                assert all((x, x) in slice_rel and (a, x) in slice_rel for x in vertices)
    assert failure_count == 8

    # A compatible obstruction to going directly from pair lifts to a
    # common fiber. Two sorts live in one seven-element algebra. On
    # 0..3 use a flat meet with bottom 0, on 4..6 use minimum.
    def b(x, y):
        if x <= 3 and y <= 3:
            return x if x == y else 0
        return min(x, y)

    domain = tuple(range(7))
    assert all(b(x, x) == x for x in domain)
    assert all(b(x, y) == b(y, x) for x, y in product(domain, repeat=2))
    assert all(b(x, b(y, z)) == b(b(x, y), z) for x, y, z in product(domain, repeat=3))
    p = {(i, a) for i in (4, 5, 6) for a in range(4) if a != i-3}
    assert closed_pairs(p, b)
    fibers = [{a for i, a in p if i == j} for j in (4, 5, 6)]
    assert not any(len(cell) == 4 for cell in fibers)
    assert all(any({x, y} <= cell for cell in fibers) for x, y in product(range(4), repeat=2))
    rel = {(x, y) for x, y in product(range(4), repeat=2)
           if any({1, x, y} <= cell for cell in fibers)}
    assert set(product(range(4), repeat=2)) - rel == {(2, 3), (3, 2)}
    assert closed_pairs(rel, b)
    print("Lifts: all 128 three-point fiber families and a closed seven-point example")


def main():
    check_reduction_and_tables()
    check_pilot()
    check_amplification()
    check_powers_and_affine()
    check_congruences_and_mixing()
    check_small_algebras()
    check_fibers()
    print("All finite controls passed.")


if __name__ == "__main__":
    main()
