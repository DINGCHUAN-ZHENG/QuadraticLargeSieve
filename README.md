# Heath-Brown's quadratic large sieve in Lean 4

A Lean 4 / Mathlib formalization of the large sieve inequality for real characters:

> **Theorem** (D. R. Heath-Brown, *A mean value estimate for real character sums*,
> Acta Arith. 72 (1995), 235–275, Theorem 1).
> For every ε > 0 there is a constant C(ε) such that for all positive integers M, N and all
> complex numbers a₁, …, a_N,
>
> ∑\*_{m ≤ M} | ∑\*_{n ≤ N} aₙ (n/m) |² ≤ C(ε) (MN)^ε (M + N) ∑\*_{n ≤ N} |aₙ|²,
>
> where ∑\* runs over positive odd squarefree integers and (n/m) is the Jacobi symbol.

The proof is complete: no `sorry`, no additional axioms, no hypotheses.

## The statement in Lean

[`QuadraticLargeSieve.lean`](QuadraticLargeSieve.lean) states the theorem using Mathlib notions
only, so the statement can be checked without reading the proof:

```lean
theorem QuadraticLargeSieve.quadratic_large_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N → ∀ a : ℕ → ℂ,
      ∑ m ∈ (Icc 1 M).filter (fun m => Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n),
              a n * ((jacobiSym (n : ℤ) m : ℤ) : ℂ)‖ ^ 2 ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
          ∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n), ‖a n‖ ^ 2
```

The same statement with the project's own abbreviations is
`QuadraticLargeSieve.HeathBrownDyadic.heathBrown : QuadraticLargeSieve.HeathBrown`
([`PrimeHBUnconditional.lean`](QuadraticLargeSieve/PrimeHBUnconditional.lean); the
definitions are in [`Arithmetic.lean`](QuadraticLargeSieve/Arithmetic.lean)).
`Arithmetic.lean` also derives the bilinear form over primes p, q ≡ 1 (mod 4),

‖ ∑_{p ≠ q ≤ X} u_p v_q (p/q) ‖ ≤ C(ε) X^{1/2+ε} ‖u‖₂ ‖v‖₂

(`weighted_of_sieve`, `bounded_weighted_of_sieve` and their real-cutoff versions; these take the
sieve as an argument `hHB : HeathBrown`, to be instantiated with `HeathBrownDyadic.heathBrown`).

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.36.0) and the
Mathlib commit are pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get     # download the Mathlib build cache
scripts/build.sh       # = lake build QuadraticLargeSieve
scripts/audit.sh       # forbidden-token scan + #print axioms
```

`scripts/audit.sh` writes its output to [`Audit/headline.out`](Audit/headline.out). The expected
axiom list for every headline theorem is the standard one:
`[propext, Classical.choice, Quot.sound]`.

## Layout

| path | content |
|---|---|
| `QuadraticLargeSieve.lean` | the main theorem, stated in Mathlib terms |
| `QuadraticLargeSieve/` | the proof: 127 modules, about 9100 lines |
| `docs/MODULES.md` | every module in dependency order with its one-paragraph description |
| `Audit/` | axiom audit (`Headline.lean`) and its recorded output (`headline.out`) |
| `scripts/` | build, audit, and the generator of `docs/MODULES.md` |

## Outline of the proof

The formalization follows Heath-Brown's paper. Roughly (see `docs/MODULES.md` for the precise
dependency order; file names carry the historical prefixes `Prime…`, `PrimeHB…`):

1. **Dyadic operator norm.** The inequality is reduced to a bound for the norm of the matrix
   ((n/m)) on dyadic blocks of odd squarefree integers, with the approximate symmetry
   in M and N of Heath-Brown's Lemma 1 —
   `PrimeHeathBrownNorm`, `PrimeHeathBrownDuality`, `PrimeDyadicBins`, `PrimeDyadicSubmatrix`,
   `PrimeHeathBrownDescent`.
2. **Initial estimate.** A first bound from the additive large sieve, itself proved here by
   Sobolev sampling — `PrimeAdditiveSieve*`, `PrimeHeathBrownInitialFourier`,
   `PrimeHeathBrownInitial`.
3. **Exponent iteration.** The scheme that turns an "improvement" step into the sharp exponent —
   `PrimeHeathBrownIteration`, `PrimeHeathBrownAmplification`, `PrimeHeathBrownScales`,
   `PrimeHeathBrownStretch`, `PrimeHeathBrownReduction`.
4. **Poisson summation and Gauss sums.** Poisson summation with a Gaussian weight for Jacobi
   symbols of odd squarefree modulus, evaluation of the quadratic Gauss sum via the theta
   function — `PrimePoisson`, `PrimeGauss*`, `PrimeThetaModular`, `PrimeGaussianPoisson`,
   `Squarefree*`, `PrimeKernel*`, `PrimeQuartic*`.
5. **Large common divisors** (Lemma 2) — `PrimeHBLargeGCD*`, `PrimeHBColumnRecurrence`,
   `PrimeHBWideComparison`.
6. **Leading terms** (Lemma 5) — `PrimeHBLeading*`.
7. **Error terms**: separation of variables in the weights and the Gram-matrix estimates
   (Lemma 10, equations (19)–(22)) — `PrimeHeathBrownWeight*`, `PrimeHBGram*`,
   `PrimeHBKernelMajorants`, `PrimeHBSectorErrors`, `PrimeHBWindow*`.
8. **Assembly** (Lemmas 7 and 8, §8) — `PrimeHBAnisotropic`, `PrimeHeathBrownBalanced`,
   `PrimeHBFrozenRecursion`, `PrimeHBPhysical*`, and finally `PrimeHBUnconditional`.

## Provenance and caveats

* The Lean code was written by AI agents, as part of a larger formalization project of the
  repository owner, and extracted from it (the import closure of the final theorem). Its
  correctness rests on the Lean kernel, not on human review of the proof scripts; the proofs
  are terse and were not written for readability.
* What a human should check is the *statement*: `QuadraticLargeSieve.lean` (one theorem) and,
  for the corollaries, the definitions at the top of `QuadraticLargeSieve/Arithmetic.lean`.
* The proof files are compiled with `autoImplicit = true` (see `lakefile.toml`).

## Reference

D. R. Heath-Brown, *A mean value estimate for real character sums*, Acta Arithmetica 72 (1995),
no. 3, 235–275.

## License

Copyright (c) 2026 DINGCHUAN-ZHENG. Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
