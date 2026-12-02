import QuadraticLargeSieve.PrimeHBLargeGCDNorm

/-! Factor the indicator of a large common divisor by Möbius inversion.
A coefficient of index e has magnitude at most τ(e), and all coefficients
at or below the threshold vanish identically. -/
noncomputable section
open Finset Function
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def cutoffAF (D:ℕ):ArithmeticFunction ℤ :=
  ⟨fun k=>if D<k then 1 else 0,by simp⟩

def mobiusCut (D:ℕ):ArithmeticFunction ℤ := μ * cutoffAF D

theorem expandCut (D k:ℕ) : (∑e∈k.divisors,mobiusCut D e) = if D<k then 1 else 0 := by
  change _=cutoffAF D k
  rw [←ArithmeticFunction.coe_zeta_mul_apply,mobiusCut,←mul_assoc,ArithmeticFunction.coe_zeta_mul_moebius,one_mul]

theorem mobiusCut_divisors (D k:ℕ) : mobiusCut D k=∑d∈k.divisors, (if D<d then μ (k/d) else 0) := by
  rw [mobiusCut,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun i j=>μ i*cutoffAF D j)]
  apply sum_congr rfl;intro d hd
  change μ (k/d)*(if D<d then 1 else 0)=_
  split_ifs <;> simp

theorem mobiusCut_small {D k:ℕ} (small:k≤D) : mobiusCut D k=0 := by
  rw [mobiusCut_divisors]
  exact sum_eq_zero (fun d hd=>if_neg (not_lt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans small)))

theorem mobiusCut_abs (D k:ℕ) : |(mobiusCut D k:ℝ)|≤τ k := by
  have bd: |mobiusCut D k| ≤ (k.divisors.card:ℤ) := by
    rw [mobiusCut_divisors]
    calc _≤∑d∈k.divisors,|if D<d then μ (k/d) else 0|:=abs_sum_le_sum_abs .. 
         _≤∑_∈k.divisors,(1:ℤ):=by
           apply sum_le_sum;intro d _;split_ifs;exact ArithmeticFunction.abs_moebius_le_one;simp
         _=_:=by simp
  unfold τ;exact_mod_cast bd

theorem gcd_weights {i j U:ℕ} (pos:i≠0) (lim:i≤U) (D:ℕ):
    (∑e∈range (U+1),if e∣i ∧ e∣j then mobiusCut D e else 0)=if D<Nat.gcd i j then 1 else 0:=by
  rw [←expandCut,←sum_filter]
  congr 1;ext e
  rw [mem_filter,mem_range,Nat.mem_divisors]
  have non:Nat.gcd i j≠0:=Nat.gcd_ne_zero_left pos
  constructor
  · rintro ⟨_,di,dj⟩;exact ⟨Nat.dvd_gcd di dj,non⟩
  · rintro ⟨h,_⟩
    have di:=dvd_trans h (Nat.gcd_dvd_left i j)
    exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero pos) di;omega,di,dvd_trans h (Nat.gcd_dvd_right i j)⟩

theorem τ_mono {e n:ℕ} (pos:n≠0) (div:e∣n):τ e≤τ n := by
  unfold τ;exact_mod_cast card_le_card (show e.divisors⊆n.divisors from
    fun d hd=>Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) div,pos⟩)

end QuadraticLargeSieve.HeathBrownDyadic.Wide
