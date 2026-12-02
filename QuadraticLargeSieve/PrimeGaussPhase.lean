import QuadraticLargeSieve.PrimeThetaModular
/-! Positive evaluation of the actual single-prime Gauss constant at primes
congruent to 1 modulo 4, including the principal square-root phase. -/
noncomputable section
open Finset Function Filter Complex Asymptotics
open scoped Topology Real
namespace QuadraticLargeSieve.HeathBrownDyadic

private theorem root_real {a:ℝ} (ha:0≤a) : (a:ℂ)^(1/2:ℂ)=(Real.sqrt a:ℂ):=by
  rw [Real.sqrt_eq_rpow,ofReal_cpow ha];push_cast;rfl

private theorem scale_root {a:ℝ} (ha:0<a) {z:ℂ} (hz:z≠0):
    ((a:ℂ)*z)^(1/2:ℂ)=(Real.sqrt a:ℂ)*z^(1/2:ℂ):=by
  have an:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  rw [←root_real ha.le,cpow_def_of_ne_zero (mul_ne_zero an hz),log_ofReal_mul ha hz,add_mul,
    Complex.exp_add,cpow_def_of_ne_zero an,cpow_def_of_ne_zero hz,Complex.ofReal_log ha.le]

private theorem unit_roots : I^(1/2:ℂ)*(-I)^(1/2:ℂ)=1:=by
  rw [cpow_def_of_ne_zero I_ne_zero,cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),log_I,log_neg_I,←Complex.exp_add]
  convert Complex.exp_zero using 2 <;> ring

private theorem roots_at_cusp {P:ℝ} (hp:0<P) :
    (P:ℂ)*factor (-1/2)*factor (2/(P:ℂ))=(Real.sqrt P:ℂ):=by
  have a: (0:ℝ)<1/2:=by norm_num
  have b:0<2/P:=div_pos (by norm_num) hp
  have v: -I*(-1/2)=((1/2:ℝ):ℂ)*I:=by push_cast;ring
  have w: -I*(2/(P:ℂ))=((2/P:ℝ):ℂ)*(-I):=by push_cast;ring
  rw [factor,factor,v,w,scale_root a I_ne_zero,scale_root b (neg_ne_zero.mpr I_ne_zero)]
  calc _=(P:ℂ)*((Real.sqrt (1/2)*Real.sqrt (2/P):ℝ):ℂ)*(I^(1/2:ℂ)*(-I)^(1/2:ℂ)):=by push_cast;ring
       _=_:=by rw [unit_roots,mul_one,←Real.sqrt_mul a.le,show (1/2:ℝ)*(2/P)=P⁻¹ by ring,Real.sqrt_inv]
               norm_cast;field_simp [(Real.sqrt_pos.mpr hp).ne'];exact (Real.sq_sqrt hp.le).symm

private theorem theta_tends {f:ℝ→ℂ} (h:Tendsto (fun T=>(f T).im) atTop atTop) :
    Tendsto (fun T=>jacobiTheta (f T)) atTop (𝓝 1):=by
  have exp0:Tendsto (fun T=>Real.exp (-Real.pi*(f T).im)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
  have b:=isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto (show Tendsto f atTop (comap im atTop) from tendsto_comap_iff.mpr h)
  exact tendsto_sub_nhds_zero_iff.mp (b.trans_tendsto exp0)

theorem chirp_positive {p:ℕ} [NeZero p] (hp:p%4=1) : chirp p=(Real.sqrt p:ℂ):=by
  let k:=p/4
  have pk:p=4*k+1:=by dsimp [k];omega
  let P:ℝ:=p
  have pp:0<P:=by dsimp [P];exact_mod_cast NeZero.pos p
  have Pn:(P:ℂ)≠0:=by exact_mod_cast pp.ne'
  have pkc:(P:ℂ)=4*(k:ℂ)+1:=by dsimp [P];exact_mod_cast pk
  let z (T:ℝ):=tau P T
  have t2 : Tendsto (fun T:ℝ=>(T^2)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide:2≠0))
  have h0:Tendsto z atTop (𝓝 (2/(P:ℂ))):=by
    have ii:=(Complex.continuous_ofReal.continuousAt.tendsto.comp t2).const_mul I
    simpa [z,tau,div_eq_mul_inv] using ii.const_add (2/(P:ℂ))
  have h2:Tendsto (fun T=>mid k (z T)) atTop (𝓝 (-1/2)) := by
    have hi:=((h0.inv₀ (div_ne_zero (by norm_num) Pn)).neg).add_const (2*(k:ℂ))
    have h2eq : (-(1:ℂ)/2) = -(2/(P:ℂ))⁻¹ + 2*(k:ℂ) := by rw [inv_div, pkc]; ring
    rw [h2eq]
    exact hi
  have hnear:Tendsto (fun T:ℝ=>(T:ℂ)^2*(-I*near k (z T))) atTop (𝓝 ((P:ℂ)^2)):=by
    have den:=(tendsto_const_nhds (x:=(1:ℂ)) (f:=(atTop:Filter ℝ))).sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp t2).const_mul (2*(k:ℂ)*P*I))
    have dh:Tendsto (fun T:ℝ=>1-2*(k:ℂ)*P*I/(T:ℂ)^2) atTop (𝓝 1):=by simpa [div_eq_mul_inv] using den
    have hdiv : Tendsto (fun T:ℝ=>(P:ℂ)^2/(1-2*(k:ℂ)*P*I/(T:ℂ)^2)) atTop (𝓝 ((P:ℂ)^2/1)) :=
      (tendsto_const_nhds (x:=(P:ℂ)^2) (f:=(atTop:Filter ℝ))).div dh (by norm_num:(1:ℂ)≠0)
    rw [div_one] at hdiv
    apply hdiv.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T t;exact (cusp_coordinates pk t).2.symm
  have hfar:Tendsto (fun T=>jacobiTheta (far k (z T))) atTop (𝓝 1):=by
    apply theta_tends
    have growth: Tendsto (fun T:ℝ=>T^2/P^2) atTop atTop:=(tendsto_pow_atTop (by decide:2≠0)).atTop_div_const (sq_pos_of_pos pp)
    apply growth.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T t
    rw [(cusp_coordinates pk t).1];simp only [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add];rfl
  have root {f:ℝ→ℂ} {a:ℂ} (h:Tendsto f atTop (𝓝 a)) (ha:a∈Complex.slitPlane) :
      Tendsto (fun T=>(f T)^(1/2:ℂ)) atTop (𝓝 (a^(1/2:ℂ))):=continuousAt_cpow_const ha |>.tendsto.comp h
  have cz (v:ℂ) (hv:v.im≠0):v∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inr hv)
  have r0:=root (h0.const_mul (-I)) (cz _ (by
    rw [show (-I)*(2/(P:ℂ))=((-(2/P):ℝ):ℂ)*I by push_cast;ring];simp [pp.ne']))
  have r2:=root (h2.const_mul (-I)) (cz _ (by norm_num [Complex.mul_im]))
  have rn:=root hnear (show (P:ℂ)^2∈slitPlane by rw [←ofReal_pow,Complex.ofReal_mem_slitPlane];exact sq_pos_of_pos pp)
  have value:((P:ℂ)^2)^(1/2:ℂ)=(P:ℂ):=by
    rw [←ofReal_pow,root_real (sq_nonneg P),Real.sqrt_sq pp.le]
  have s: Tendsto (fun T:ℝ=>((T:ℂ)^2*(-I*near k (z T)))^(1/2:ℂ)*factor (mid k (z T))*factor (z T)*
          ((T:ℂ)⁻¹*jacobiTheta (z T))) atTop (𝓝 ((Real.sqrt P:ℂ)*(chirp p/P))):=by
    have H:=((rn.mul r2).mul r0).mul (theta_chirp_limit p)
    change Tendsto _ _ (𝓝 ((((P:ℂ)^2)^(1/2:ℂ))*factor (-1/2)*factor (2/(P:ℂ))*(chirp p/P))) at H
    rwa [value,roots_at_cusp pp] at H
  have u:=hfar.congr' (f₂:=fun T:ℝ=>((T:ℂ)^2*(-I*near k (z T)))^(1/2:ℂ)*factor (mid k (z T))*factor (z T)*
            ((T:ℂ)⁻¹*jacobiTheta (z T))) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T t
    have nz:(T:ℂ)≠0:=by exact_mod_cast t.ne'
    have nv:near k (z T)≠0:=by
      have hh:=(cusp_coordinates pk t).1
      intro e;change far k (z T)=_ at hh;rw [far,e,inv_zero,neg_zero] at hh
      have ii:=congrArg Complex.im hh
      simp only [zero_im,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add] at ii
      exact (div_pos (sq_pos_of_pos t) (sq_pos_of_pos pp)).ne' ii.symm
    rw [modular_word k (cusp_tau_pos t),←Complex.ofReal_pow,scale_root (sq_pos_of_pos t) (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) nv),Real.sqrt_sq t.le]
    unfold factor;dsimp [z];field_simp)
  have eq:=tendsto_nhds_unique s u
  have e:(Real.sqrt P:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr pp).ne'
  apply mul_left_cancel₀ (a:=(Real.sqrt P:ℂ)) e
  rw [←pow_two,←Complex.ofReal_pow,Real.sq_sqrt pp.le]
  field_simp [Pn] at eq
  exact eq

theorem localGauss_positive {p:ℕ} [Fact p.Prime] (hp:p%4=1) : localGauss p=(Real.sqrt p:ℂ):=by
  simpa only [chirp,chirp_eq_gauss hp] using chirp_positive hp

end QuadraticLargeSieve.HeathBrownDyadic
