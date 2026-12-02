import QuadraticLargeSieve.PrimeGaussianLimit
import Mathlib.Analysis.SumIntegralComparisons
/-! The actual Euler main term for the positive square-cofactor sum arising
after Poisson completion of a Gaussian majorant. -/
noncomputable section
open Finset Function Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace QuadraticLargeSieve.HeathBrownDyadic

def quart (r x:ℝ) := Real.exp (-Real.pi*(r*x)^4)
def quartMass := ∫ x in Ioi (0:ℝ),quart 1 x
def quartSum (r:ℝ):=∑'n:ℕ,quart r (n+1)

theorem quart_integrable {r:ℝ} (hr:0<r):IntegrableOn (quart r) (Ioi 0) := by
  have b:0<Real.pi*r^4:=mul_pos Real.pi_pos (pow_pos hr _)
  have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (b:=Real.pi*r^4) (s:=0) (p:=(4:ℕ)) (by norm_num) (by norm_num) b
  unfold quart
  simpa only [Real.rpow_zero,one_mul,Real.rpow_natCast,quart,mul_pow,neg_mul,mul_assoc] using h

theorem quart_integral {r:ℝ} (hr:0<r) : (∫ x in Ioi (0:ℝ),quart r x)=quartMass/r:=by
  have h:=integral_comp_mul_left_Ioi (quart 1) 0 hr
  simpa only [quartMass,quart,one_mul,mul_zero,smul_eq_mul,div_eq_inv_mul] using h

theorem quart_partial {r:ℝ} (hr:0<r) (n:ℕ) :
    (∑i∈Finset.range n,quart r (i+1))≤∫x in (0:ℝ)..n,quart r x ∧
    (∫x in (0:ℝ)..n,quart r x)≤∑i∈Finset.range n,quart r i:=by
  have mono:AntitoneOn (quart r) (Set.Icc 0 (0+(n:ℝ))):=by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (mul_nonneg hr.le hx.1) (mul_le_mul_of_nonneg_left hxy hr.le) 4)
      (neg_nonpos.mpr Real.pi_pos.le)
  constructor
  · simpa using mono.sum_le_integral
  · simpa using mono.integral_le_sum

theorem quart_summable {r:ℝ} (hr:0<r):Summable (fun n:ℕ=>quart r (n+1)):=by
  apply summable_of_sum_range_le (c:=quartMass/r) (fun n=>(Real.exp_pos _).le)
  intro n;apply (quart_partial hr n).1.trans
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _),←quart_integral hr]
  exact setIntegral_mono_set (quart_integrable hr) (Filter.Eventually.of_forall fun _=>(Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ h=>h.1)

theorem quart_discrepancy {r:ℝ} (hr:0<r) :
    0≤quartMass/r-quartSum r ∧ quartMass/r-quartSum r≤1:=by
  have ii:=intervalIntegral_tendsto_integral_Ioi 0 (quart_integrable hr) tendsto_natCast_atTop_atTop
  rw [quart_integral hr] at ii
  have ss:Summable (fun n:ℕ=>quart r n):=(summable_nat_add_iff 1).mp (by simpa using quart_summable hr)
  have shift:=ss.sum_add_tsum_nat_add 1
  simp only [sum_range_one,Nat.cast_zero,quart,mul_zero,zero_pow (by decide:4≠0),Real.exp_zero,Nat.cast_add,Nat.cast_one] at shift
  have cost : (∑'n:ℕ,quart r n)=1+quartSum r:=shift.symm
  constructor
  · exact sub_nonneg.mpr (le_of_tendsto_of_tendsto' (quart_summable hr).hasSum.tendsto_sum_nat ii
      (fun n=>(quart_partial hr n).1))
  · apply sub_le_iff_le_add.mpr
    rw [←cost];exact le_of_tendsto_of_tendsto' ii ss.hasSum.tendsto_sum_nat (fun n=>(quart_partial hr n).2)

end QuadraticLargeSieve.HeathBrownDyadic
