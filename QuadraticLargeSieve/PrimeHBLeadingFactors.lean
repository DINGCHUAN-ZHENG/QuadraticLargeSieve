import QuadraticLargeSieve.PrimeHBLeadingCutoff
import QuadraticLargeSieve.PrimeHBPrimitiveRows
import Mathlib.Data.Nat.Totient

/-! The actual leading multipliers, including the primitive character and
Euler's totient ratio, before contraction against the column coefficients. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading
open PrimitiveRows

def twist (Q n:ℕ):ℝ:=ch Q n/Real.sqrt n

theorem twist_mul (Q a b:ℕ) : twist Q (a*b)=twist Q a*twist Q b := by
  simp only [twist,ch,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
    div_mul_div_comm]

def kappa (D Q:ℕ):ℝ:=∑e∈D.divisors,(μ e:ℝ)*twist Q e

def reciprocal : ArithmeticFunction ℚ := ⟨fun n=>(n:ℚ)⁻¹,by simp⟩

theorem reciprocal_mult : IsMultiplicative reciprocal := by
  constructor
  · simp [reciprocal]
  · intro m n _;simp [reciprocal,mul_comm]

theorem totient_sum {D:ℕ} (sf:Squarefree D) :
    (D.totient:ℝ)/D=∑e∈D.divisors,(μ e:ℝ)/(e:ℝ) := by
  have h:=IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree reciprocal reciprocal_mult sf
  have t:=Nat.totient_eq_mul_prod_factors D
  change (∏p∈D.primeFactors,(1-(p:ℚ)⁻¹))=∑d∈D.divisors,(μ d:ℚ)*(d:ℚ)⁻¹ at h
  rw [h] at t
  have dn:(D:ℚ)≠0:=by exact_mod_cast sf.ne_zero
  have eq:(D.totient:ℚ)/D=∑d∈D.divisors,(μ d:ℚ)/(d:ℚ):=by
    rw [t];simp only [div_eq_mul_inv];field_simp
  have eR:=congrArg (fun z:ℚ=>(z:ℝ)) eq
  push_cast at eR;exact eR

theorem twist_square {Q:ℕ} (qp:Q≠0) {e:ℕ} (cop:e.Coprime Q):
    twist Q (e^2)=1/(e:ℝ) := by
  letI : NeZero Q:=⟨qp⟩
  have one:=jacobiSym.sq_one' (a:=(e:ℤ)) (b:=Q) (by rw [Int.gcd_natCast_natCast];exact cop)
  simp only [twist,ch,Nat.cast_pow,one,Int.cast_one,Real.sqrt_sq (Nat.cast_nonneg e)]

theorem factor_square {D Q:ℕ} (sf:Squarefree D) (qp:Q≠0) (cop:D.Coprime Q) :
    (∑e∈D.divisors,(μ e:ℝ)*twist Q (e^2))=(D.totient:ℝ)/D := by
  rw [totient_sum sf];apply sum_congr rfl;intro e he
  rw [twist_square qp (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors he) cop)];ring

end QuadraticLargeSieve.HeathBrownDyadic.Leading
