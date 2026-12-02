import QuadraticLargeSieve.SquarefreeGaussian
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient

/-! Removal of all ramified primes from the real Gaussian's square cofactors.
The formulas use the ordinary positive divisors and the actual Möbius function. -/
noncomputable section
open Finset Function ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic

def primitiveCofactors (Q:ℕ) (r:ℝ):ℝ:=∑'k:ℕ,if k.Coprime Q then quartWeight r k else 0
def sieveDensity (Q:ℕ):ℝ:=∑d∈Q.divisors,(μ d:ℝ)/d

theorem divisor_coprime_test {Q:ℕ} (hq:Q≠0) (k:ℕ):
    (∑d∈Q.divisors,if d∣k then μ d else 0)=(if k.Coprime Q then 1 else 0):=by
  classical
  have seteq:Q.divisors.filter (·∣k)=(k.gcd Q).divisors:=by
    ext d
    simp only [mem_filter,Nat.mem_divisors,hq,ne_eq,Nat.gcd_eq_zero_iff,false_and,
      and_false,not_false_eq_true,and_true,Nat.dvd_gcd_iff]
    tauto
  rw [←sum_filter,seteq,←coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

private theorem restricted_summable' {r:ℝ} (hr:0<r) (d:ℕ):Summable (restricted d r):=by
  have sum:Summable (quartWeight r):=by
    apply (summable_nat_add_iff 1).mp;simpa [quartWeight] using quart_summable hr
  apply Summable.of_norm_bounded sum.norm;intro n;by_cases h:d∣n <;> simp [restricted,h]

theorem primitive_split {Q:ℕ} (hq:Q≠0) {r:ℝ} (hr:0<r):
    primitiveCofactors Q r=∑d∈Q.divisors,(μ d:ℝ)*quartSum (r*d):=by
  classical
  have point (k:ℕ):(if k.Coprime Q then quartWeight r k else 0)=
      ∑d∈Q.divisors,(μ d:ℝ)*restricted d r k:=by
    have e:(∑d∈Q.divisors,if d∣k then (μ d:ℝ) else 0)=(if k.Coprime Q then (1:ℝ) else 0):=by
      exact_mod_cast divisor_coprime_test hq k
    calc _=(∑d∈Q.divisors,if d∣k then (μ d:ℝ) else 0)*quartWeight r k:=by
           rw [e];by_cases c:k.Coprime Q <;> simp [c]
         _=_:=by rw [sum_mul];apply sum_congr rfl;intro d _;by_cases h:d∣k <;> simp [restricted,h]
  unfold primitiveCofactors
  simp_rw [point]
  rw [Summable.tsum_finsetSum (fun d _=>(restricted_summable' hr d).mul_left _)]
  apply sum_congr rfl;intro d hd;rw [tsum_mul_left,restricted_sum (Nat.pos_of_mem_divisors hd) hr]

theorem primitive_discrepancy {Q:ℕ} (hq:Q≠0) {r:ℝ} (hr:0<r):
    |primitiveCofactors Q r-sieveDensity Q*quartMass/r|≤Q.divisors.card:=by
  classical
  have main:sieveDensity Q*quartMass/r=∑d∈Q.divisors,(μ d:ℝ)*(quartMass/(r*d)):=by
    unfold sieveDensity;rw [sum_mul,sum_div];apply sum_congr rfl;intro d _;ring
  rw [primitive_split hq hr,main,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc _≤∑_d∈Q.divisors,(1:ℝ):=by
          apply sum_le_sum;intro d hd
          have rp:0<r*d:=mul_pos hr (by exact_mod_cast Nat.pos_of_mem_divisors hd)
          have v:=quart_discrepancy rp
          rw [←mul_sub,abs_mul]
          exact mul_le_one₀ (by exact_mod_cast (abs_moebius_le_one (n:=d))) (abs_nonneg _)
            (abs_le.mpr ⟨by linarith only [v.2],by linarith only [v.1]⟩)
       _=_:=by simp

end QuadraticLargeSieve.HeathBrownDyadic
