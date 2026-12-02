import QuadraticLargeSieve.PrimeQuarticPoisson
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Uniform decay and log-scale differentiation of the positive samples of
any genuine Schwartz function, including the dual quartic kernel. -/
noncomputable section
open Finset Function Complex Set
namespace QuadraticLargeSieve.HeathBrownDyadic.Quartic

def euler (f:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) Complex.ofRealCLM.hasTemperateGrowth
    (SchwartzMap.derivCLM ℝ ℂ f)
theorem euler_apply (f:SchwartzMap ℝ ℂ) (x:ℝ):euler f x=deriv f x*(x:ℂ):=rfl

def zetaTerm (k n:ℕ):ℝ:=(((n:ℝ)+1)^k)⁻¹
theorem zetaTerm_summable {k:ℕ} (hk:1<k):Summable (zetaTerm k):=by
  exact ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr hk)).congr (fun n => by simp [zetaTerm])

theorem sample_envelope (f:SchwartzMap ℝ ℂ) (k:ℕ):
    ∃C:ℝ,0<C ∧ ∀r:ℝ,0<r→∀n:ℕ,‖f (r*(n+1))‖≤C/r^k*zetaTerm k n:=by
  obtain ⟨C,hC,b⟩:=f.decay k 0
  refine ⟨C,hC,?_⟩
  intro r hr n
  have nn:0<(n:ℝ)+1:=by positivity
  have u:=b (r*(n+1))
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos (mul_pos hr nn),mul_pow] at u
  rw [zetaTerm,←div_eq_mul_inv,le_div_iff₀ (pow_pos nn k),le_div_iff₀ (pow_pos hr k)]
  linarith only [u]

theorem sample_decay (f:SchwartzMap ℝ ℂ) {k:ℕ} (hk:1<k):
    ∃C:ℝ,0≤C ∧ ∀r:ℝ,0<r→‖sample f r‖≤C/r^k:=by
  obtain ⟨A,ha,b⟩:=sample_envelope f k
  let S:=∑'n:ℕ,zetaTerm k n
  have sn:0≤S:=tsum_nonneg (fun n=>by dsimp [zetaTerm];positivity)
  refine ⟨A*S,mul_nonneg ha.le sn,?_⟩
  intro r hr
  have s:=sample_summable f hr.ne'
  have v:=Summable.tsum_le_tsum (b r hr) s.norm ((zetaTerm_summable hk).mul_left (A/r^k))
  rw [tsum_mul_left] at v
  exact (norm_tsum_le_tsum_norm s.norm).trans (v.trans_eq (by dsimp [S];ring))

theorem sample_log_deriv (f:SchwartzMap ℝ ℂ) (x:ℝ):
    HasDerivAt (fun z:ℝ=>sample f (Real.exp z)) (sample (euler f) (Real.exp x)) x:=by
  let g (n:ℕ) (z:ℝ):=f (Real.exp z*(n+1))
  let dg (n:ℕ) (z:ℝ):=euler f (Real.exp z*(n+1))
  obtain ⟨C,hC,b⟩:=sample_envelope (euler f) 2
  let a:=Real.exp (x-1)
  have ap:0<a:=Real.exp_pos _
  have xin:x∈Ioo (x-1) (x+1):=⟨by linarith,by linarith⟩
  let u (n:ℕ):=C/a^2*zetaTerm 2 n
  have summ:Summable u:=(zetaTerm_summable (by decide:1<2)).mul_left _
  have d (n:ℕ) (z:ℝ):HasDerivAt (g n) (dg n z) z:=by
    have h1 : HasDerivAt (fun z : ℝ => Real.exp z * ((n : ℝ) + 1)) (Real.exp z * ((n : ℝ) + 1)) z :=
      (Real.hasDerivAt_exp z).mul_const ((n : ℝ) + 1)
    have hdiff : DifferentiableAt ℝ (⇑f) (Real.exp z * ((n : ℝ) + 1)) :=
      (f.smooth 1).differentiable one_ne_zero (Real.exp z * ((n : ℝ) + 1))
    have t := hdiff.hasDerivAt.scomp z h1
    have heq : (Real.exp z * ((n : ℝ) + 1)) • deriv (⇑f) (Real.exp z * ((n : ℝ) + 1)) = dg n z := by
      simp only [dg, euler_apply, Complex.real_smul, mul_comm]
    rw [heq] at t
    exact t
  have bound (n:ℕ) (z:ℝ) (hz:z∈Ioo (x-1) (x+1)):‖dg n z‖≤u n:=by
    have low:a≤Real.exp z:=Real.exp_le_exp.mpr hz.1.le
    exact (b _ (Real.exp_pos _) n).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC.le (pow_pos ap 2) (pow_le_pow_left₀ ap.le low 2)) (by dsimp [zetaTerm];positivity))
  change HasDerivAt (fun z => ∑' n, g n z) (∑' n, dg n x) x
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := dg) summ isOpen_Ioo isPreconnected_Ioo
    (fun n z _=>d n z) bound xin (sample_summable f (Real.exp_pos x).ne') xin

end QuadraticLargeSieve.HeathBrownDyadic.Quartic
