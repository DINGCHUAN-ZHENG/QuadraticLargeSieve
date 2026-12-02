import QuadraticLargeSieve.PrimeQuarticSchwartz
/-! Actual Poisson remainder for the positive quartic lattice sum. -/
noncomputable section
open Finset Function Complex MeasureTheory Set
open scoped FourierTransform
namespace QuadraticLargeSieve.HeathBrownDyadic.Quartic

def dilate (f:SchwartzMap ℝ ℂ) {r:ℝ} (hr:r≠0):SchwartzMap ℝ ℂ:=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 r hr)) f

theorem dilate_apply (f:SchwartzMap ℝ ℂ) {r:ℝ} (hr:r≠0) (x:ℝ):
    dilate f hr x=f (r*x):=by change f (x*r)=_;rw [mul_comm]

abbrev hat (f:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=SchwartzMap.fourierTransformCLM ℝ f

theorem hat_dilate (f:SchwartzMap ℝ ℂ) {r:ℝ} (hr:r≠0) (ξ:ℝ):
    hat (dilate f hr) ξ=(|r⁻¹|:ℝ) • hat f (ξ/r):=by
  change 𝓕 (fun x => dilate f hr x) ξ = |r⁻¹| • 𝓕 (fun x => f x) (ξ / r)
  simp only [Real.fourier_real_eq_integral_exp_smul, dilate_apply]
  rw [←Measure.integral_comp_mul_left]
  apply integral_congr_ae;filter_upwards with x;congr 3;push_cast;field_simp [show (r:ℂ)≠0 by exact_mod_cast hr]

def sample (f:SchwartzMap ℝ ℂ) (r:ℝ):ℂ:=∑'n:ℕ,f (r*(n+1))
theorem grid_summable (f:SchwartzMap ℝ ℂ) {r:ℝ} (hr:r≠0):
    Summable (fun n:ℤ=>f (r*n)):=by simpa only [dilate_apply] using schwartz_summable (dilate f hr)
theorem sample_summable (f:SchwartzMap ℝ ℂ) {r:ℝ} (hr:r≠0):
    Summable (fun n:ℕ=>f (r*(n+1))):=by
  have e:Summable (fun n:ℕ=>f (r*n)):=((grid_summable f hr).comp_injective (Nat.cast_injective (R:=ℤ))).congr (fun n => by simp)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr e

theorem even_split (f:SchwartzMap ℝ ℂ) (even:∀x,f (-x)=f x) {r:ℝ} (hr:r≠0):
    (∑'k:ℤ,f (r*k))=f 0+2*sample f r:=by
  have s:=grid_summable f hr
  have sn:Summable (fun n:ℕ=>f (r*n)):=(s.comp_injective (Nat.cast_injective (R:=ℤ))).congr (fun n => by simp)
  have shift:=sn.sum_add_tsum_nat_add 1
  simp only [sum_range_one,Nat.cast_zero,mul_zero,Nat.cast_add,Nat.cast_one] at shift
  rw [←tsum_nat_add_neg_add_one s]
  simp only [Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,mul_neg,even]
  rw [sn.tsum_add (sample_summable f hr)]
  change _+sample f r=f 0+2*sample f r
  change f 0+sample f r=_ at shift;rw [←shift];ring

theorem sample_poisson (f:SchwartzMap ℝ ℂ) (even:∀x,f (-x)=f x) {r:ℝ} (pos:0<r):
    f 0+2*sample f r=(r:ℂ)⁻¹*((hat f) 0+2*sample (hat f) r⁻¹):=by
  have hneg:dilate f (by norm_num:(-1:ℝ)≠0)=f:=by ext x;simp [dilate_apply,even]
  have eh (x:ℝ):hat f (-x)=hat f x:=by
    have e:=hat_dilate f (by norm_num:(-1:ℝ)≠0) x
    simpa [hneg,div_neg] using e.symm
  have p:=(dilate f pos.ne').tsum_eq_tsum_fourier 0
  change (∑'n:ℤ,dilate f pos.ne' (0+n))=∑'n:ℤ,hat (dilate f pos.ne') n*fourier n (↑(0:ℝ):UnitAddCircle) at p
  simp only [dilate_apply,zero_add,AddCircle.coe_zero,fourier_eval_zero,mul_one,hat_dilate,
    abs_of_nonneg (inv_nonneg.mpr pos.le),Complex.real_smul,Complex.ofReal_inv,tsum_mul_left] at p
  rw [←even_split f even pos.ne',←even_split (hat f) eh (inv_ne_zero pos.ne')]
  simpa only [div_eq_inv_mul] using p

theorem hat_test_zero:hat test 0=(2*quartMass:ℝ):=by
  change 𝓕 (test:ℝ→ℂ) 0=_
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  change (∫ x:ℝ,(quart 1 x:ℂ))=_
  rw [integral_complex_ofReal (f:=quart 1)]
  congr 1
  have e:∀x:ℝ,quart 1 |x|=quart 1 x:=by
    intro x;unfold quart;simp only [one_mul];rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  simpa only [e,quartMass] using (integral_comp_abs (f:=quart 1))

def remainder (r:ℝ):ℂ:=(quartSum r:ℂ)-quartMass/r+1/2

theorem remainder_dual {r:ℝ} (hr:0<r):
    remainder r=(r:ℂ)⁻¹*sample (hat test) r⁻¹:=by
  have ev (x:ℝ):test (-x)=test x:=by change (quart 1 (-x):ℂ)=(quart 1 x:ℂ);apply congrArg Complex.ofReal;unfold quart;congr 2;ring
  have p:=sample_poisson test ev hr
  have e:sample test r=(quartSum r:ℂ):=by
    rw [sample,quartSum,Complex.ofReal_tsum]
    apply tsum_congr;intro n;change (quart 1 _ :ℂ)=_;congr 1;simp [quart]
  rw [show test 0=1 by change (quart 1 0:ℂ)=1;simp [quart],e,hat_test_zero,Complex.ofReal_mul,Complex.ofReal_ofNat] at p
  unfold remainder;rw [div_eq_mul_inv];linear_combination p/2

end QuadraticLargeSieve.HeathBrownDyadic.Quartic
