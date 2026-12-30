# The domain-size cutoff for symmetric operations in finite clones

**Qian Peng and Peiwei Wu** · Preprint v1.0.0 · December 30, 2026

Corresponding author Qian Peng can be reached at <qianpeng@student.unimelb.edu.au>.

## The result

Let $K$ be a clone on a finite set $D$ of size $d \ge 1$. If $K$ contains a totally symmetric operation of each arity $1,\ldots,d$, then it contains one of every arity $m \ge 1$. This proves [Brady and Mui’s 2021 Conjecture 1](https://math.mit.edu/research/highschool/primes/materials/2020/Brady-Mui.pdf).

Symmetry means invariance under every permutation of the input positions, with arbitrary repetitions. The output may depend on multiplicities. The theorem assumes neither idempotence nor conservativity and imposes no restriction to particular relational templates such as directed trees.

The bound is sharp for every prime $d$. On the field of $d$ elements, the clone of linear forms whose coefficients sum to one has a symmetric member of arity $m$ exactly when $d$ does not divide $m$.

## Reading the proof

[The manuscript](main.tex) includes the full proof and bibliography in a single LaTeX file. Section 2 reduces the problem to a common fixed point for the action of the symmetric group on the tables of all terms of a given arity. A fixed table supplies one term that works for every input.

Sections 3–6 prove the fixed-point assertion for homomorphic images of subalgebras of finite powers. In a minimal counterexample, a single coordinate would determine the quotient map, bounding the size of the image by $d$.

Sections 7–8 give the prime examples and counterexamples to several possible shortcuts. They also explain how to decide whether a clone has symmetric operations of every positive arity when membership of operation tables is decidable.

## Running the finite checks

[The verification script](verify.py) uses Python 3.9 or later and only the standard library. Run it from the directory containing the script with assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

The checks cover unary reductions, term tables, local updates, tolerance relations, permutation powers, affine examples, congruences, and common lifts. A successful run ends with `All finite controls passed.`, exits with status 0, and writes nothing to standard error. These computations illustrate the arguments on finite examples. The proof for arbitrary domain size and arity is self-contained.

## Citation and license

Qian Peng and Peiwei Wu. *The domain-size cutoff for symmetric operations in finite clones*. Preprint, v1.0.0, December 30, 2026. [Repository](https://github.com/zxcipo753/brady-mui-finite-clone-symmetric-operations-cutoff).

[CITATION.cff](CITATION.cff) gives the preferred article citation. [Zenodo metadata](.zenodo.json) describes the preprint. This release is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## Author contributions and AI assistance

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
