import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
open Finset
namespace QuadraticLargeSieve

def oddSquarefree (X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (fun n => Odd n ∧ Squarefree n)

def primesOneModFour (X : ℕ) : Finset ℕ := by
  classical exact (oddSquarefree X).filter fun p => p.Prime ∧ p%4 = 1

theorem mem_primes {p X} : p ∈ primesOneModFour X ↔ p ≤ X ∧ p.Prime ∧ p%4 = 1 := by
  classical
  simp only [primesOneModFour, oddSquarefree, mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.2, h.2⟩
  · rintro ⟨hpX, hp, hm⟩
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    exact ⟨⟨⟨hp.pos, hpX⟩, ho, hp.prime.squarefree⟩, hp, hm⟩

def symbol (n m : ℕ) : ℂ := (jacobiSym n m : ℤ)

theorem symbol_at_prime (n p : ℕ) [Fact p.Prime] :
    symbol n p = (legendreSym p n : ℤ) := by rw [symbol, jacobiSym.legendreSym.to_jacobiSym]

theorem symbol_diag {p : ℕ} (hp : p.Prime) : symbol p p = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [symbol_at_prime, (legendreSym.eq_zero_iff p _).mpr (by simp)]
  simp

def normSq (s : Finset ℕ) (u : ℕ → ℂ) : ℝ := ∑ n ∈ s, ‖u n‖^2

def transform (s : Finset ℕ) (u : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ s, u n * symbol n m

/-- Explicit p ≠ q, including for weights extended arbitrarily outside the prime set. -/
def weightedPairs (X : ℕ) (u v : ℕ → ℂ) : ℂ :=
  ∑ q ∈ primesOneModFour X, ∑ p ∈ primesOneModFour X,
    if p ≠ q then v q * (u p * symbol p q) else 0

theorem weightedPairs_transform (X : ℕ) (u v : ℕ → ℂ) :
    weightedPairs X u v = ∑ q ∈ primesOneModFour X, v q * transform (primesOneModFour X) u q := by
  unfold weightedPairs
  apply sum_congr rfl
  intro q hq
  rw [transform, mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases heq : p = q
  · subst p
    simp [symbol_diag (mem_primes.mp hq).2.1]
  · simp [heq]

/-- The external squarefree quadratic large sieve, before specialization to primes. -/
def HeathBrown : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ M L : ℕ, 0 < M → 0 < L → ∀ a : ℕ → ℂ,
    normSq (oddSquarefree M) (transform (oddSquarefree L) a) ≤
      C * ((M:ℝ) * L)^ε * ((M:ℝ)+L) * normSq (oddSquarefree L) a

private theorem transform_extend (X : ℕ) (u : ℕ → ℂ) (q : ℕ) :
    transform (oddSquarefree X) (fun p => if p ∈ primesOneModFour X then u p else 0) q =
    transform (primesOneModFour X) u q := by
  classical
  simp only [transform, ite_mul, zero_mul, ← sum_filter]
  congr 1
  ext p
  simp [primesOneModFour, and_assoc]

private theorem normSq_extend (X : ℕ) (u : ℕ → ℂ) :
    normSq (oddSquarefree X) (fun p => if p ∈ primesOneModFour X then u p else 0) =
    normSq (primesOneModFour X) u := by
  classical
  unfold normSq
  simp_rw [apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter]
  congr 1
  ext p
  simp [primesOneModFour, and_assoc]

/-- Specialization of the full sieve, retaining the original coefficient norms. -/
theorem weighted_of_sieve (hHB : HeathBrown) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ u v : ℕ → ℂ,
      ‖weightedPairs X u v‖ ≤ C * (X:ℝ)^(1/2 + ε) *
        Real.sqrt (normSq (primesOneModFour X) u) *
        Real.sqrt (normSq (primesOneModFour X) v) := by
  classical
  obtain ⟨C, hC, h⟩ := hHB ε he
  refine ⟨Real.sqrt (2*C), by positivity, ?_⟩
  intro X hX u v
  let s := primesOneModFour X
  let F := transform s u
  let K := Real.sqrt (2*C) * (X:ℝ)^(1/2+ε)
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs : s ⊆ oddSquarefree X := filter_subset _ _
  have hh := h X X hX hX (fun p => if p ∈ primesOneModFour X then u p else 0)
  simp only [normSq_extend, funext (transform_extend X u)] at hh
  have hKsq : K^2 = C*((X:ℝ)*X)^ε*((X:ℝ)+X) := by
    dsimp [K]
    rw [Real.rpow_add hx, ← Real.sqrt_eq_rpow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hx.le, Real.mul_rpow hx.le hx.le]
    ring
  have hF : normSq s F ≤ K^2 * normSq s u := by
    calc
      _ ≤ normSq (oddSquarefree X) F := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
      _ ≤ _ := by rw [hKsq]; exact hh
  have hcs : ‖weightedPairs X u v‖ ≤ Real.sqrt (normSq s v) * Real.sqrt (normSq s F) := by
    rw [weightedPairs_transform]
    change ‖∑ q ∈ s, v q * F q‖ ≤ _
    calc
      _ ≤ ∑ q ∈ s, ‖v q * F q‖ := norm_sum_le _ _
      _ = ∑ q ∈ s, ‖v q‖ * ‖F q‖ := by simp only [norm_mul]
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  calc
    _ ≤ _ := hcs
    _ ≤ Real.sqrt (normSq s v) * Real.sqrt (K^2 * normSq s u) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]; dsimp [K,s]; ring

theorem prime_symbol_symm {X p q : ℕ} (hp : p ∈ primesOneModFour X)
    (hq : q ∈ primesOneModFour X) : symbol p q = symbol q p := by
  have hp4 := (mem_primes.mp hp).2.2
  have hq4 := (mem_primes.mp hq).2.2
  unfold symbol
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega : q%2=1))]

/-- The uniform bounded-weight estimate, without a dependence of C on either weight. -/
theorem bounded_weighted_of_sieve (hHB : HeathBrown) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ u v : ℕ → ℂ,
      (∀ p ∈ primesOneModFour X, ‖u p‖ ≤ 1) → (∀ p ∈ primesOneModFour X, ‖v p‖ ≤ 1) →
      ‖weightedPairs X u v‖ ≤ C * (X:ℝ)^(1/2 + ε) * (primesOneModFour X).card := by
  obtain ⟨C, hC, h⟩ := weighted_of_sieve hHB ε he
  refine ⟨C, hC, ?_⟩
  intro X hX u v hu hv
  let s := primesOneModFour X
  have hb (w : ℕ → ℂ) (hw : ∀ p ∈ s, ‖w p‖ ≤ 1) : normSq s w ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ s, (1:ℝ) := sum_le_sum fun p hp => pow_le_one₀ (norm_nonneg _) (hw p hp)
      _ = _ := by simp
  have hprod := mul_le_mul (Real.sqrt_le_sqrt (hb u hu)) (Real.sqrt_le_sqrt (hb v hv))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hprod
  apply (h X hX u v).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

def extendWeight {X : ℕ} (u : ↥(primesOneModFour X) → ℂ) (p : ℕ) : ℂ :=
  if h : p ∈ primesOneModFour X then u ⟨p,h⟩ else 0

@[simp] theorem restrict_extend {X : ℕ} (u : ↥(primesOneModFour X) → ℂ)
    (p : ↥(primesOneModFour X)) : extendWeight u p = u p := by simp [extendWeight, p.2]

theorem mem_real_cutoff {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ primesOneModFour ⌊x⌋₊ ↔ (p:ℝ) ≤ x ∧ p.Prime ∧ p%4 = 1 := by
  rw [mem_primes, Nat.le_floor_iff hx]

private theorem primes_zero : primesOneModFour 0 = ∅ := by
  ext p
  simp [mem_primes]
  rintro rfl
  decide

theorem weighted_real_of_sieve (hHB : HeathBrown) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ u v : ℕ → ℂ,
      ‖weightedPairs ⌊x⌋₊ u v‖ ≤ C * x^(1/2 + ε) *
        Real.sqrt (normSq (primesOneModFour ⌊x⌋₊) u) *
        Real.sqrt (normSq (primesOneModFour ⌊x⌋₊) v) := by
  obtain ⟨C, hC, h⟩ := weighted_of_sieve hHB ε he
  refine ⟨C,hC,?_⟩
  intro x hx u v
  by_cases hpos : 0 < ⌊x⌋₊
  · apply (h _ hpos u v).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx.le) (by linarith)) hC.le
  · have hz : ⌊x⌋₊ = 0 := by omega
    simp [hz, weightedPairs, primes_zero, normSq]

theorem bounded_weighted_real_of_sieve (hHB : HeathBrown) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ u v : ℕ → ℂ,
      (∀ p ∈ primesOneModFour ⌊x⌋₊, ‖u p‖ ≤ 1) →
      (∀ p ∈ primesOneModFour ⌊x⌋₊, ‖v p‖ ≤ 1) →
      ‖weightedPairs ⌊x⌋₊ u v‖ ≤ C * x^(1/2+ε) * (primesOneModFour ⌊x⌋₊).card := by
  obtain ⟨C,hC,h⟩ := bounded_weighted_of_sieve hHB ε he
  refine ⟨C,hC,?_⟩
  intro x hx u v hu hv
  by_cases hpos : 0 < ⌊x⌋₊
  · apply (h _ hpos u v hu hv).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx.le) (by linarith)) hC.le
  · have hz : ⌊x⌋₊ = 0 := by omega
    simp [hz, weightedPairs, primes_zero]

end QuadraticLargeSieve
