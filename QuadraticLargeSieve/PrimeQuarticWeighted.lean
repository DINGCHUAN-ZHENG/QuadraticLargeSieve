import QuadraticLargeSieve.PrimeQuarticBounds
/-! Normalized sample-error weights for both the large- and small-argument
regimes. Bounds retain the gain before applying two-dimensional separation. -/
noncomputable section
open Finset Function Complex Set
namespace QuadraticLargeSieve.HeathBrownDyadic.Quartic

def expWeight (c z:ℝ):ℂ:=(Real.exp (c*z):ℂ)
theorem expWeight_deriv (c z:ℝ):
    HasDerivAt (expWeight c) ((c:ℂ)*expWeight c z) z:=by
  have h:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (((hasDerivAt_id z).const_mul c).exp)
  simp only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_mul,id_eq,mul_one,mul_comm] at h
  exact h

theorem smooth_exp_factor {F D E:ℝ→ℂ} (fd:∀x,HasDerivAt F (D x) x)
    (dd:∀x,HasDerivAt D (E x) x) (c C:ℝ) (nn:0≤C)
    (b:∀x,‖expWeight c x*F x‖≤C ∧ ‖expWeight c x*D x‖≤C ∧ ‖expWeight c x*E x‖≤C):
    ∃A:ℝ,0≤A ∧ Nonempty (Separate.SmoothWeight (fun z=>expWeight c z*F z) A):=by
  let V (z:ℝ):=expWeight c z*F z
  let D₁ (z:ℝ):=(c:ℂ)*(expWeight c z*F z)+expWeight c z*D z
  let D₂ (z:ℝ):=(c:ℂ)^2*(expWeight c z*F z)+2*(c:ℂ)*(expWeight c z*D z)+expWeight c z*E z
  have first (z:ℝ):HasDerivAt V (D₁ z) z:=by
    convert (expWeight_deriv c z).mul (fd z) using 1;dsimp [D₁];ring
  have second (z:ℝ):HasDerivAt D₁ (D₂ z) z:=by
    convert ((first z).const_mul (c:ℂ)).add ((expWeight_deriv c z).mul (dd z)) using 1
    dsimp [D₁,D₂];ring
  let a:=‖(c:ℂ)‖
  let A:ℝ:=(a+1)^2*C
  have an:0≤a:=norm_nonneg _
  have big:C≤A:=by
    change C≤(a+1)^2*C
    exact le_mul_of_one_le_left nn (by nlinarith only [an,sq_nonneg a])
  have d1 (z:ℝ):‖D₁ z‖≤A:=by
    apply (norm_add_le ..).trans
    rw [norm_mul]
    have h:=mul_le_mul_of_nonneg_left (b z).1 an
    change a*_≤_ at h
    have u:=mul_nonneg (show 0≤a^2+a by positivity) nn
    dsimp only [A];linarith only [h,(b z).2.1,u]
  have d2 (z:ℝ):‖D₂ z‖≤A:=by
    apply (norm_add_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    rw [norm_mul ((c:ℂ)^2) _,norm_pow,norm_mul (2*(c:ℂ)) _,norm_mul (2:ℂ) _,Complex.norm_ofNat]
    have h:=mul_le_mul_of_nonneg_left (b z).1 (sq_nonneg a)
    have u:=mul_le_mul_of_nonneg_left (b z).2.1 (show 0≤2*a by positivity)
    change a^2*_+2*a*_+_≤(a+1)^2*C
    linarith only [h,u,(b z).2.2]
  exact ⟨A,nn.trans big,⟨⟨D₁,first,fun z=>(b z).1.trans big,d1,fun x y=>Separate.increment second d2 y x⟩⟩⟩

theorem smooth_short (j:ℕ):∃C:ℝ,0≤C ∧ Nonempty
    (Separate.SmoothWeight (fun z=>expWeight (-(j:ℝ)) z*logR z) C):=by
  obtain ⟨A,a,left⟩:=log_rapid j
  obtain ⟨B,b,right⟩:=log_global
  apply smooth_exp_factor logR_deriv logD_deriv _ (max A B) (le_trans a (le_max_left ..))
  intro z
  have est (q:ℂ) (l:z≤0→‖q‖≤A*Real.exp (j*z)) (r:‖q‖≤B):
      ‖expWeight (-(j:ℝ)) z*q‖≤max A B:=by
    rw [norm_mul,expWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rcases le_total z 0 with neg|pos
    · apply (mul_le_mul_of_nonneg_left (l neg) (Real.exp_pos _).le).trans
      rw [neg_mul,Real.exp_neg,show (Real.exp ((j:ℝ)*z))⁻¹*(A*Real.exp ((j:ℝ)*z))=A by
        field_simp [(Real.exp_pos _).ne']]
      exact le_max_left .. 
    · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) pos))).trans (r.trans (le_max_right ..))
  exact ⟨est _ (fun h=>(left z h).1) (right z).1,est _ (fun h=>(left z h).2.1) (right z).2.1,
    est _ (fun h=>(left z h).2.2) (right z).2.2⟩

theorem primal_weighted_long (f:SchwartzMap ℝ ℂ):
    ∃C:ℝ,0≤C ∧ ∀z:ℝ,0≤z→‖expWeight 1 z*primal f z‖≤C:=by
  obtain ⟨C,h,b⟩:=sample_decay f (k:=2) (by decide)
  refine ⟨C,h,?_⟩;intro z hz
  rw [norm_mul,expWeight,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (b _ (Real.exp_pos _)) (Real.exp_pos _).le).trans
  rw [show Real.exp z * (C / (Real.exp z)^2)=C/Real.exp z by field_simp]
  exact div_le_self h (Real.one_le_exp hz)

theorem smooth_long:∃C:ℝ,0≤C ∧ Nonempty
    (Separate.SmoothWeight (fun z=>expWeight 1 z*rawR z) C):=by
  obtain ⟨A,hA,raw⟩:=log_global
  obtain ⟨B,hB,p⟩:=primal_weighted_long test
  obtain ⟨C,hC,d⟩:=primal_weighted_long (euler test)
  obtain ⟨D,hD,e⟩:=primal_weighted_long (euler (euler test))
  let H:ℝ:=A+B+C+D+‖(quartMass:ℂ)‖+1
  have hH:0≤H:=by dsimp [H];positivity
  apply smooth_exp_factor (fun x=>(logR_deriv x).sub_const (1/2:ℂ)) logD_deriv _ H hH
  intro z
  rcases le_total z 0 with neg|pos
  · have w:‖expWeight 1 z‖≤1:=by simp only [expWeight,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_one_iff.mpr neg
    have bd (q:ℂ) (hq:‖q‖≤A+1):‖expWeight 1 z*q‖≤H:=by
      rw [norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) w).trans
      dsimp [H];linarith only [hq,hB,hC,hD,norm_nonneg (quartMass:ℂ)]
    exact ⟨bd _ ((norm_sub_le ..).trans (by linarith only [(raw z).1,show ‖(1/2:ℂ)‖≤1 by norm_num])),
      bd _ (by linarith only [(raw z).2.1]),bd _ (by linarith only [(raw z).2.2])⟩
  · have one:expWeight 1 z*(Real.exp (-z):ℂ)=1:=by rw [expWeight,one_mul,←Complex.ofReal_mul,←Real.exp_add];simp
    have eq:expWeight 1 z*((quartMass:ℂ)*Real.exp (-z))=(quartMass:ℂ):=by
      rw [mul_left_comm,one,mul_one]
    have rw0:expWeight 1 z*(logR z-1/2)=expWeight 1 z*primal test z-quartMass:=by
      rw [log_primal,add_sub_cancel_right,mul_sub,eq]
    rw [rw0,logD,logDD,mul_add,mul_sub,eq]
    dsimp only [H]
    exact ⟨(norm_sub_le ..).trans (by linarith only [p z pos,hA,hC,hD]),
      (norm_add_le ..).trans (by linarith only [d z pos,hA,hB,hD]),
      (norm_sub_le ..).trans (by linarith only [e z pos,hA,hB,hC])⟩

end QuadraticLargeSieve.HeathBrownDyadic.Quartic
