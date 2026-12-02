import QuadraticLargeSieve.Arithmetic
import Mathlib.Data.ZMod.QuotientRing
noncomputable section
open scoped BigOperators
namespace QuadraticLargeSieve

/-- Complete-period orthogonality of two distinct prime quadratic characters.
Here the same integer a.val is used in both actual Jacobi symbols. -/
theorem complete_prime_correlation (X : ℕ) (p q : ℕ)
    (hp : p ∈ primesOneModFour X) (hq : q ∈ primesOneModFour X) (hne : p ≠ q) :
    letI : NeZero (p*q) := ⟨Nat.mul_ne_zero (mem_primes.mp hp).2.1.ne_zero (mem_primes.mp hq).2.1.ne_zero⟩
    ∑ a : ZMod (p*q), symbol a.val p * symbol a.val q = 0 := by
  letI : Fact p.Prime := ⟨(mem_primes.mp hp).2.1⟩
  letI : Fact q.Prime := ⟨(mem_primes.mp hq).2.1⟩
  letI : NeZero (p*q) := ⟨Nat.mul_ne_zero (Nat.Prime.ne_zero Fact.out) (Nat.Prime.ne_zero Fact.out)⟩
  let E := ZMod.chineseRemainder ((Nat.coprime_primes (mem_primes.mp hp).2.1 (mem_primes.mp hq).2.1).mpr hne)
  let F (z : ZMod p × ZMod q) := ((quadraticChar (ZMod p) z.1 : ℤ):ℂ)*((quadraticChar (ZMod q) z.2 : ℤ):ℂ)
  have he (a : ZMod (p*q)) : E a = ((a.val:ZMod p),(a.val:ZMod q)) := by
    exact (congrArg E (ZMod.natCast_zmod_val a)).symm.trans (map_natCast E a.val)
  have ht (a : ZMod (p*q)) : F (E a) = symbol a.val p*symbol a.val q := by
    rw [he,symbol_at_prime,symbol_at_prime]
    simp [F,legendreSym]
  have hz : ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ):ℂ) = 0 := by
    have hm := (mem_primes.mp hp).2.2
    exact_mod_cast quadraticChar_sum_zero (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  calc
    _ = ∑ a : ZMod (p*q),F (E a) := Finset.sum_congr rfl (fun a _=>(ht a).symm)
    _ = ∑ z : ZMod p × ZMod q,F z := E.toEquiv.sum_comp F
    _ = 0 := by rw [Fintype.sum_prod_type];simp only [F,←Finset.mul_sum,←Finset.sum_mul,hz,zero_mul]

end QuadraticLargeSieve
