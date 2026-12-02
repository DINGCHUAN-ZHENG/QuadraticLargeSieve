import QuadraticLargeSieve.PrimeQuarticEuler
import QuadraticLargeSieve.PrimeHeathBrownWeightDifferences

/-! The actual primal remainder and its dual convention as concrete
globally bounded smooth weights for finite dyadic separation. -/
noncomputable section
open Finset Function Complex Set
namespace QuadraticLargeSieve.HeathBrownDyadic.Quartic

theorem primal_long (f:SchwartzMap ℝ ℂ):∃C:ℝ,0≤C ∧ ∀z:ℝ,0≤z→‖primal f z‖≤C:=by
  obtain ⟨C,h,b⟩:=sample_decay f (k:=2) (by decide)
  refine ⟨C,h,fun z hz=>(b _ (Real.exp_pos _)).trans ?_⟩
  apply div_le_self h
  exact one_le_pow₀ (Real.one_le_exp hz)

theorem log_long:∃C:ℝ,0≤C ∧ ∀z:ℝ,0≤z→‖logR z‖≤C ∧ ‖logD z‖≤C ∧ ‖logDD z‖≤C:=by
  obtain ⟨A,a,b⟩:=primal_long test
  obtain ⟨B,c,d⟩:=primal_long (euler test)
  obtain ⟨D,e,f⟩:=primal_long (euler (euler test))
  let p:ℝ:=‖(quartMass:ℂ)‖
  have pp:0≤p:=norm_nonneg _
  refine ⟨A+B+D+p+1,by linarith,?_⟩
  intro z hz
  have scalar:‖(quartMass:ℂ)*(Real.exp (-z):ℂ)‖≤p:=by
    rw [norm_mul];change p*‖((Real.exp (-z):ℝ):ℂ)‖≤p
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right pp (Real.exp_le_one_iff.mpr (by linarith))
  have one:‖(1/2:ℂ)‖≤1:=by norm_num
  rw [log_primal,logD,logDD]
  refine ⟨(norm_add_le ..).trans ?_,(norm_add_le ..).trans ?_,(norm_sub_le ..).trans ?_⟩
  · linarith only [norm_sub_le (primal test z) ((quartMass:ℂ)*Real.exp (-z)),b z hz,scalar,c,e,one]
  · linarith only [d z hz,scalar,a,e]
  · linarith only [f z hz,scalar,a,c]

theorem log_global:∃C:ℝ,0≤C ∧ ∀z:ℝ,‖logR z‖≤C ∧ ‖logD z‖≤C ∧ ‖logDD z‖≤C:=by
  obtain ⟨A,a,b⟩:=log_long
  obtain ⟨B,c,d⟩:=log_rapid 0
  refine ⟨max A B,le_trans a (le_max_left ..),?_⟩
  intro z
  rcases le_total 0 z with hz|hz
  · obtain ⟨u,v,w⟩:=b z hz;exact ⟨u.trans (le_max_left ..),v.trans (le_max_left ..),w.trans (le_max_left ..)⟩
  · have t:=d z hz;simp only [Nat.cast_zero,zero_mul,Real.exp_zero,mul_one] at t
    exact ⟨t.1.trans (le_max_right ..),t.2.1.trans (le_max_right ..),t.2.2.trans (le_max_right ..)⟩

theorem smooth_remainder:∃C:ℝ,0≤C ∧ Nonempty (Separate.SmoothWeight logR C):=by
  obtain ⟨C,h,b⟩:=log_global
  exact ⟨C,h,⟨⟨logD,logR_deriv,fun z=>(b z).1,fun z=>(b z).2.1,
    fun x y=>Separate.increment logD_deriv (fun z=>(b z).2.2) y x⟩⟩⟩

def rawR (z:ℝ):ℂ:=logR z-1/2

theorem smooth_raw:∃C:ℝ,0≤C ∧ Nonempty (Separate.SmoothWeight rawR C):=by
  obtain ⟨C,h,⟨w⟩⟩:=smooth_remainder
  refine ⟨C+1,by linarith,⟨⟨w.slope,fun z=>(w.deriv z).sub_const _,?_,?_,?_⟩⟩⟩
  · intro x;apply (norm_sub_le ..).trans
    linarith only [w.value x,show ‖(1/2:ℂ)‖≤1 by norm_num]
  · intro x;linarith only [w.first x]
  · intro x y;exact (w.second x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end QuadraticLargeSieve.HeathBrownDyadic.Quartic
