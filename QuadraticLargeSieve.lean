import QuadraticLargeSieve.PrimeHBUnconditional

/-!
# Heath-Brown's quadratic large sieve

This file states the main result of the repository in terms of Mathlib notions only, so that
the statement can be checked without reading the proof.

For positive integers `M`, `N` and arbitrary complex numbers `a n`,

  `∑*_{m ≤ M} |∑*_{n ≤ N} a n · (n/m)|² ≤ C(ε) · (M N)^ε · (M + N) · ∑*_{n ≤ N} |a n|²`,

where `∑*` runs over positive odd squarefree integers and `(n/m)` is the Jacobi symbol.
This is Theorem 1 of

* D. R. Heath-Brown, *A mean value estimate for real character sums*,
  Acta Arith. **72** (1995), 235–275.

The proof lives in the directory `QuadraticLargeSieve/`; its last step is
`QuadraticLargeSieve.HeathBrownDyadic.heathBrown` in `QuadraticLargeSieve/PrimeHBUnconditional.lean`.
-/

set_option autoImplicit false

open Finset

namespace QuadraticLargeSieve

/-- **Heath-Brown's quadratic large sieve** (Heath-Brown 1995, Theorem 1).

For every `ε > 0` there is a constant `C > 0` such that for all positive integers `M`, `N` and
all complex coefficients `a`,

  `∑*_{m ≤ M} ‖∑*_{n ≤ N} a n · (n/m)‖² ≤ C · (M N)^ε · (M + N) · ∑*_{n ≤ N} ‖a n‖²`,

the sums being over odd squarefree `m ∈ [1, M]`, `n ∈ [1, N]`, and `(n/m)` the Jacobi symbol
(`jacobiSym n m`). -/
theorem quadratic_large_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N → ∀ a : ℕ → ℂ,
      ∑ m ∈ (Icc 1 M).filter (fun m => Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n),
              a n * ((jacobiSym (n : ℤ) m : ℤ) : ℂ)‖ ^ 2 ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
          ∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n), ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := HeathBrownDyadic.heathBrown ε hε
  refine ⟨C, hC, fun M N hM hN a => ?_⟩
  have key := h M N hM hN a
  simp only [normSq, transform, symbol, oddSquarefree] at key
  exact key

end QuadraticLargeSieve
