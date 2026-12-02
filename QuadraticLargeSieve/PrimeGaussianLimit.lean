import QuadraticLargeSieve.PrimeGaussFactor
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Normed.Group.Tannery
/-! Exact Gaussian sampling on a translated real lattice, normalized for
shrinking frequency and uniform finite periodic weights. -/
noncomputable section
open Finset Function Filter Asymptotics Complex
open scoped Topology FourierTransform Real
namespace QuadraticLargeSieve.HeathBrownDyadic

private theorem gaussian_decay (b:ℝ) (hb:0<b) :
    (fun x:ℝ=>Complex.exp (-↑Real.pi*(b:ℂ)*(x:ℂ)^2))=O[cocompact ℝ] (fun x:ℝ=>|x|^(-2:ℝ)):=by
  have h:=isLittleO_exp_neg_mul_sq_cocompact (a:=((Real.pi*b:ℝ):ℂ)) (by simpa using mul_pos Real.pi_pos hb) (-2)
  simpa only [Complex.ofReal_mul,neg_mul] using h.isBigO

theorem gaussian_translate (b:ℝ) (hb:0<b) (x:ℝ) :
    (Real.sqrt b:ℂ)*(∑'n:ℤ,Complex.exp (-↑Real.pi*(b:ℂ)*((x+n:ℝ):ℂ)^2)) =
      ∑'k:ℤ,Complex.exp (-↑Real.pi/(b:ℂ)*(k:ℂ)^2)*fourier k (x:UnitAddCircle) := by
  let f (t:ℝ):=Complex.exp (-↑Real.pi*(b:ℂ)*(t:ℂ)^2)
  have F:=fourier_gaussian_pi (b:=(b:ℂ)) (by simpa using hb)
  have L : (b:ℂ)^(1/2:ℂ)=(Real.sqrt b:ℂ):=by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hb.le];push_cast;rfl
  have hF : (𝓕 f)=O[cocompact ℝ] (fun t:ℝ=>|t|^(-2:ℝ)):=by
    rw [show 𝓕 f=_ from F,L]
    simpa only [one_div,Complex.ofReal_inv,div_eq_mul_inv] using
      (gaussian_decay b⁻¹ (inv_pos.mpr hb)).const_mul_left (1/(Real.sqrt b:ℂ))
  have e:=Real.tsum_eq_tsum_fourier_of_rpow_decay (f:=f) (by unfold f;fun_prop)
    (by norm_num : (1:ℝ)<2) (gaussian_decay b hb) hF x
  rw [show 𝓕 f=_ from F,L] at e
  change (Real.sqrt b:ℂ)*(∑' n:ℤ,f (x+n))=_
  rw [e,←tsum_mul_left]
  apply tsum_congr;intro k
  have nonzero : (Real.sqrt b:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hb).ne'
  push_cast;field_simp

theorem gaussian_lattice_limit (x:ℝ):
    Tendsto (fun T:ℝ=>(T:ℂ)⁻¹*(∑'n:ℤ,Complex.exp (-↑Real.pi/((T:ℂ)^2)*((x+n:ℝ):ℂ)^2))) atTop (𝓝 1):=by
  let term (T:ℝ) (k:ℤ):=Complex.exp (-↑Real.pi*(T:ℂ)^2*(k:ℂ)^2)*fourier k (x:UnitAddCircle)
  have dominated : Summable (fun k:ℤ=>Real.exp (-Real.pi*(k:ℝ)^2)):=by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 (by norm_num:0<(1:ℝ)) 0
  have realterm (T:ℝ) (k:ℤ) : term T k=(Real.exp (-Real.pi*T^2*(k:ℝ)^2):ℂ)*fourier k (x:UnitAddCircle):=by simp only [term,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast]
  have ht (k:ℤ) : Tendsto (fun T:ℝ=>term T k) atTop (𝓝 (if k=0 then 1 else 0)):=by
    by_cases kz:k=0
    · subst k;simpa [term] using (tendsto_const_nhds (x:=(1:ℂ)) (f:=atTop))
    · rw [if_neg kz]
      have en : Tendsto (fun T:ℝ=> -(Real.pi*(k:ℝ)^2)*T^2) atTop atBot:=
        (tendsto_pow_atTop (by decide:2≠0)).const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos Real.pi_pos (sq_pos_of_ne_zero (by exact_mod_cast kz))))
      have he:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp en)
      have m:=he.mul_const (fourier k (x:UnitAddCircle))
      convert m using 1
      · funext T;rw [realterm];congr 3;ring
      · simp
  have bd : ∀ᶠ T:ℝ in atTop,∀k:ℤ,‖term T k‖≤Real.exp (-Real.pi*(k:ℝ)^2):=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht k
    rw [realterm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),fourier_apply,Circle.norm_coe,mul_one]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0≤T^2-1 by nlinarith) (mul_nonneg Real.pi_pos.le (sq_nonneg (k:ℝ)))]
  have zl:=tendsto_tsum_of_dominated_convergence dominated ht bd
  have sumZero : (∑'k:ℤ,if k=0 then (1:ℂ) else 0)=1:=by simp
  rw [sumZero] at zl
  apply zl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hp
  have g:=gaussian_translate (T^2)⁻¹ (by positivity) x
  rw [Real.sqrt_inv,Real.sqrt_sq hp.le] at g
  simpa only [term,Complex.ofReal_inv,Complex.ofReal_pow,div_inv_eq_mul,div_eq_mul_inv,inv_inv] using g.symm
end QuadraticLargeSieve.HeathBrownDyadic
