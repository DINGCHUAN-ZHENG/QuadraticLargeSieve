import QuadraticLargeSieve.SquarefreeGaussian
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The genuine quartic exponential that arises on writing a Gaussian
index as a square times its squarefree kernel is a Schwartz function. -/
noncomputable section
open Finset Function Polynomial
open scoped ContDiff
namespace QuadraticLargeSieve.HeathBrownDyadic
namespace Quartic

def jet : ℕ→Polynomial ℝ
  | 0=>1
  | n+1=>(jet n).derivative-C (4*Real.pi)*X^3*jet n

theorem jet_deriv (n:ℕ) (x:ℝ):
    HasDerivAt (fun y:ℝ=>(jet n).eval y*quart 1 y) ((jet (n+1)).eval x*quart 1 x) x:=by
  have q:HasDerivAt (quart 1) ((-Real.pi*(4*x^3))*quart 1 x) x:=by
    rw [show quart 1=fun y:ℝ=>Real.exp (-Real.pi*y^4) from funext fun y=>by simp [quart]]
    convert (((hasDerivAt_id x).pow 4).const_mul (-Real.pi)).exp using 1 <;> simp <;> ring
  convert ((jet n).hasDerivAt x).mul q using 1
  simp [jet];ring

theorem complex_jet (n:ℕ) (x:ℝ):
    iteratedDeriv n (fun y:ℝ=>(quart 1 y:ℂ)) x=((jet n).eval x*quart 1 x:ℝ):=by
  induction n generalizing x with
  | zero=>simp [jet]
  | succ n ih=>
    rw [iteratedDeriv_succ,funext ih]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (jet_deriv n x)).deriv

theorem monomial_bound (k:ℕ) (x:ℝ):
    |x|^k*quart 1 x≤k.factorial:=by
  have f:1≤(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have p:0≤Real.pi*x^4:=mul_nonneg Real.pi_pos.le (by positivity)
  have qt:quart 1 x=(Real.exp (Real.pi*x^4))⁻¹:=by simp [quart,←Real.exp_neg]
  rw [qt,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  by_cases small:|x|≤1
  · exact (pow_le_one₀ (abs_nonneg _) small).trans (one_le_mul_of_one_le_of_one_le f (Real.one_le_exp p))
  · have hx:1≤|x|:=(le_of_lt (not_le.mp small))
    have z:|x|≤Real.pi*x^4:=calc
      _≤|x|^4:=by simpa using pow_le_pow_right₀ hx (by decide:1≤4)
      _=x^4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
      _≤_:=le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])
    have b:=(div_le_iff₀ (by positivity:(0:ℝ)<k.factorial)).mp (Real.pow_div_factorial_le_exp _ p k)
    exact (pow_le_pow_left₀ (abs_nonneg _) z k).trans (by linarith only [b])

theorem poly_bound (p:Polynomial ℝ) (k:ℕ):∃C:ℝ,∀x:ℝ,|x|^k*|p.eval x| *quart 1 x≤C:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain ⟨A,a⟩:=hp;obtain ⟨B,b⟩:=hq
    use A+B;intro x;rw [eval_add]
    calc _≤|x|^k*(|p.eval x|+|q.eval x|)*quart 1 x:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) (Real.exp_pos _).le 
         _≤_:=by linarith only [a x,b x]
  | monomial n c=>
    use |c| *(k+n).factorial;intro x
    rw [eval_monomial,abs_mul,abs_pow]
    have b:=mul_le_mul_of_nonneg_left (monomial_bound (k+n) x) (abs_nonneg c)
    rw [pow_add] at b;linarith only [b]

def test : SchwartzMap ℝ ℂ where
  toFun x:=(quart 1 x:ℂ)
  smooth':=by
    have h:ContDiff ℝ ∞ (quart 1):=by unfold quart;fun_prop
    exact Complex.ofRealCLM.contDiff.comp h
  decay' k n:=by
    obtain ⟨c,b⟩:=poly_bound (jet n) k
    use c;intro x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,complex_jet]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<quart 1 x from Real.exp_pos _)]
    exact (mul_assoc ..).symm.le.trans (b x)

end Quartic
end QuadraticLargeSieve.HeathBrownDyadic
