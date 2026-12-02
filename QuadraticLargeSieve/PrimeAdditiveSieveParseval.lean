import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
open Finset MeasureTheory Real Complex
open scoped BigOperators ComplexConjugate
namespace QuadraticLargeSieve.AdditiveSieve

def rate (k : ℤ) : ℂ := k * (2 * Real.pi * Complex.I)

def wave (k : ℤ) (x : ℝ) : ℂ := Complex.exp (rate k * x)

def poly (A : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ A, a n * wave n x

theorem wave_cont (k : ℤ) : Continuous (wave k) := by unfold wave; fun_prop

theorem poly_cont (A : Finset ℕ) (a : ℕ → ℂ) : Continuous (poly A a) := by
  unfold poly
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (wave_cont _))

theorem rate_norm (n : ℕ) : ‖rate n‖ = 2 * Real.pi * n := by
  simp [rate, norm_mul, Real.pi_pos.le, mul_comm]

theorem wave_deriv (k : ℤ) (x : ℝ) : HasDerivAt (wave k) (wave k x * rate k) x := by
  have h1 : HasDerivAt (fun z : ℂ => rate k * z) (rate k) (x : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (x : ℂ)).const_mul (rate k)
  exact ((Complex.hasDerivAt_exp (rate k * (x : ℂ))).comp (x : ℂ) h1).comp_ofReal

theorem poly_deriv (A : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly A a) (poly A (fun n => a n * rate n) x) x := by
  unfold poly
  have h := HasDerivAt.fun_sum (u := A) (fun n _ => (wave_deriv (n : ℤ) x).const_mul (a n))
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem wave_pair (m n : ℕ) (x : ℝ) :
    wave m x * conj (wave n x) = wave ((m:ℤ)-n) x := by
  unfold wave rate
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  have two : conj (2:ℂ) = 2 := map_ofNat _ 2
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I,two]
  ring

theorem wave_integral (k : ℤ) : (∫ x in (0:ℝ)..2, wave k x) = if k=0 then 2 else 0 := by
  by_cases h : k=0
  · subst k; simp [wave,rate]
  · rw [if_neg h]
    have nz : rate k ≠ 0 := by
      unfold rate
      exact mul_ne_zero (by exact_mod_cast h) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    unfold wave
    rw [integral_exp_mul_complex nz]
    have h2 := Complex.exp_int_mul_two_pi_mul_I (k*2)
    push_cast at h2
    rw [show rate k * ((2:ℝ):ℂ) = (k*2:ℂ)*(2*Real.pi*I) by unfold rate; push_cast; ring,h2]
    simp

private theorem gram (m n : ℕ) (b c : ℂ) :
    (∫ x in (0:ℝ)..2, (b * wave m x) * conj (c * wave n x)) =
      if m=n then (2:ℂ)*(b*conj c) else 0 := by
  simp_rw [map_mul,show ∀x:ℝ,(b*wave m x)*(conj c*conj (wave n x)) =
      (b*conj c)*(wave m x * conj (wave n x)) by intro;ring,wave_pair]
  rw [intervalIntegral.integral_const_mul,wave_integral]
  by_cases h:m=n
  · subst m; simp [mul_comm]
  · simp [h, sub_ne_zero.mpr (by exact_mod_cast h : (m:ℤ) ≠ n)]

theorem parseval (A : Finset ℕ) (a : ℕ → ℂ) :
    (∫ x in (0:ℝ)..2, ‖poly A a x‖^2) = 2*∑n∈A, ‖a n‖^2 := by
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  push_cast
  have expand (x:ℝ) : ((‖poly A a x‖:ℝ):ℂ)^2 =
      ∑ m ∈ A, ∑ n ∈ A, (a m * wave m x) * conj (a n * wave n x) := by
    rw [←Complex.mul_conj']; simp [poly,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]
  simp_rw [expand]
  let term (m n:ℕ) (x:ℝ) := (a m * wave m x) * conj (a n * wave n x)
  have c (m n:ℕ) : Continuous (term m n) :=
    (continuous_const.mul (wave_cont _)).mul (Complex.continuous_conj.comp (continuous_const.mul (wave_cont _)))
  change (∫x in (0:ℝ)..2, ∑m∈A, ∑n∈A, term m n x) = _
  rw [intervalIntegral.integral_finsetSum (fun m _ => (continuous_finsetSum _ (fun n _ => c m n)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun n _ => (c _ n).intervalIntegrable ..)]
  simp only [term, gram]
  simp [Finset.sum_ite_eq, Complex.mul_conj', Finset.mul_sum]

end QuadraticLargeSieve.AdditiveSieve
