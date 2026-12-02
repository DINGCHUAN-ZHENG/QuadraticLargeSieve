import QuadraticLargeSieve.PrimeQuarticShell

/-! Both representations of the logarithmic quartic remainder and its
first two derivatives. Each has arbitrary-order vanishing at the short
end, since all dual functions are genuine Schwartz functions. -/
noncomputable section
open Finset Function Complex Set
namespace QuadraticLargeSieve.HeathBrownDyadic.Quartic

def primal (f:SchwartzMap ℝ ℂ) (z:ℝ):ℂ:=sample f (Real.exp z)
def dual (f:SchwartzMap ℝ ℂ) (z:ℝ):ℂ:=(Real.exp (-z):ℂ)*primal f (-z)
def step (f:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=f+euler f

theorem sample_add (f g:SchwartzMap ℝ ℂ) {r:ℝ} (h:0<r):
    sample (f+g) r=sample f r+sample g r:=by
  exact (sample_summable f h.ne').tsum_add (sample_summable g h.ne')

theorem minus_exp_deriv (z:ℝ):HasDerivAt (fun x:ℝ=>(Real.exp (-x):ℂ)) (-(Real.exp (-z):ℂ)) z:=by
  have e:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_neg z).exp
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,neg_mul,one_mul,mul_neg,mul_one,Complex.ofReal_neg] using e

theorem dual_deriv (f:SchwartzMap ℝ ℂ) (z:ℝ):HasDerivAt (dual f) (-dual (step f) z) z:=by
  have d:HasDerivAt (fun z:ℝ=>primal f (-z)) (-primal (euler f) (-z)) z:=by
    simpa only [primal,Function.comp_def,neg_one_smul] using (sample_log_deriv f (-z)).scomp z (hasDerivAt_neg z)
  have hd := (minus_exp_deriv z).mul d
  have heq : -(Real.exp (-z):ℂ) * primal f (-z) + (Real.exp (-z):ℂ) * -primal (euler f) (-z) = -dual (step f) z := by
    unfold dual primal step
    rw [sample_add _ _ (Real.exp_pos _)]
    ring
  rw [heq] at hd
  exact hd

def logR (z:ℝ):ℂ:=remainder (Real.exp z)
def logD (z:ℝ):ℂ:=primal (euler test) z+(quartMass:ℂ)*Real.exp (-z)
def logDD (z:ℝ):ℂ:=primal (euler (euler test)) z-(quartMass:ℂ)*Real.exp (-z)

theorem log_primal (z:ℝ):logR z=primal test z-(quartMass:ℂ)*Real.exp (-z)+1/2:=by
  have e:primal test z=(quartSum (Real.exp z):ℂ):=by
    rw [primal,sample,quartSum,Complex.ofReal_tsum];apply tsum_congr;intro n;change (quart 1 _:ℂ)=_;congr 1;simp [quart]
  rw [e,logR,remainder,Real.exp_neg,Complex.ofReal_inv,div_eq_mul_inv]

theorem log_dual (z:ℝ):logR z=dual (hat test) z:=by
  rw [logR,remainder_dual (Real.exp_pos z),dual,primal,Real.exp_neg,Complex.ofReal_inv]

theorem logR_deriv (z:ℝ):HasDerivAt logR (logD z) z:=by
  rw [funext log_primal]
  have d:=((sample_log_deriv test z).sub ((minus_exp_deriv z).const_mul (quartMass:ℂ))).add_const (1/2:ℂ)
  have heq : sample (euler test) (Real.exp z) - (quartMass:ℂ) * -(Real.exp (-z):ℂ) = logD z := by
    unfold logD primal; ring
  rw [heq] at d
  exact d

theorem logD_deriv (z:ℝ):HasDerivAt logD (logDD z) z:=by
  have d:=(sample_log_deriv (euler test) z).add ((minus_exp_deriv z).const_mul (quartMass:ℂ))
  have heq : sample (euler (euler test)) (Real.exp z) + (quartMass:ℂ) * -(Real.exp (-z):ℂ) = logDD z := by
    unfold logDD primal; ring
  rw [heq] at d
  exact d

theorem logD_dual (z:ℝ):logD z= -dual (step (hat test)) z:=by
  have d:=logR_deriv z;rw [funext log_dual] at d
  exact d.unique (dual_deriv (hat test) z)

theorem logDD_dual (z:ℝ):logDD z=dual (step (step (hat test))) z:=by
  have d:=logD_deriv z;rw [funext logD_dual] at d
  simpa using d.unique ((dual_deriv (step (hat test)) z).neg)

theorem dual_rapid (f:SchwartzMap ℝ ℂ) (j:ℕ):
    ∃C:ℝ,0≤C ∧ ∀z:ℝ,z≤0→‖dual f z‖≤C*Real.exp (j*z):=by
  obtain ⟨C,hC,b⟩:=sample_decay f (k:=j+2) (by omega)
  refine ⟨C,hC,fun z hz=>?_⟩
  have e:=mul_le_mul_of_nonneg_left (b _ (Real.exp_pos (-z))) (Real.exp_pos (-z)).le
  rw [dual,primal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply e.trans
  have pow:(Real.exp (-z))^(j+2)=Real.exp ((j+2:ℕ)*(-z)) :=(Real.exp_nat_mul ..).symm
  rw [pow,div_eq_mul_inv,←Real.exp_neg,show Real.exp (-z)*(C*Real.exp (-((j+2:ℕ)*(-z))))=
      C*(Real.exp (-z)*Real.exp (-((j+2:ℕ)*(-z)))) by ring,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC;apply Real.exp_le_exp.mpr;push_cast;nlinarith only [hz]

theorem log_rapid (j:ℕ):∃C:ℝ,0≤C ∧ ∀z:ℝ,z≤0→
    ‖logR z‖≤C*Real.exp (j*z) ∧ ‖logD z‖≤C*Real.exp (j*z) ∧ ‖logDD z‖≤C*Real.exp (j*z):=by
  obtain ⟨A,a,b⟩:=dual_rapid (hat test) j
  obtain ⟨B,c,d⟩:=dual_rapid (step (hat test)) j
  obtain ⟨D,e,f⟩:=dual_rapid (step (step (hat test))) j
  refine ⟨A+B+D,by linarith,?_⟩
  intro z hz;rw [log_dual,logD_dual,logDD_dual,norm_neg]
  have pos:0≤Real.exp (j*z):=(Real.exp_pos _).le
  exact ⟨(b z hz).trans (mul_le_mul_of_nonneg_right (by linarith) pos),
    (d z hz).trans (mul_le_mul_of_nonneg_right (by linarith) pos),
    (f z hz).trans (mul_le_mul_of_nonneg_right (by linarith) pos)⟩

end QuadraticLargeSieve.HeathBrownDyadic.Quartic
