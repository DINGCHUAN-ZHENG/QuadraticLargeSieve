import QuadraticLargeSieve.PrimeHBLargeGCDSame

/-! On the column classes from the one-sided Gaussian descent, changing
the sign of the original row leaves each weighted pair unchanged. -/
noncomputable section
open Finset ComplexConjugate
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def intPair (i j:ℕ) (a:ℕ→ℂ) (m:ℤ) : ℝ :=
  ((a i*(jacobiSym m i:ℂ))*conj (a j*(jacobiSym m j:ℂ))).re

theorem intPair_coe (i j:ℕ) (a:ℕ→ℂ) (m:Positive) : intPair i j a m.val=pairTerm i j a m := rfl

theorem mono_pair_even {a:ℕ→ℂ} (mono:Mono a) (i j:ℕ) (m:ℤ) : intPair i j a (-m)=intPair i j a m := by
  obtain ⟨r,hr,h⟩:=mono
  by_cases hi:i%4=r
  · by_cases hj:j%4=r
    · rcases hr with rfl|rfl
      · simp only [intPair,jacobiSym.neg m (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hi)),
          jacobiSym.neg m (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hj)),ZMod.χ₄_nat_one_mod_four hi,
          ZMod.χ₄_nat_one_mod_four hj,one_mul]
      · simp only [intPair,jacobiSym.neg m (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hi)),
          jacobiSym.neg m (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hj)),ZMod.χ₄_nat_three_mod_four hi,
          ZMod.χ₄_nat_three_mod_four hj,neg_one_mul,one_mul,Int.cast_neg,mul_neg,map_neg,neg_mul,neg_neg]
    · simp [intPair,h j hj]
  · simp [intPair,h i hi]

end QuadraticLargeSieve.HeathBrownDyadic.Wide
