import QuadraticLargeSieve.PrimeHBLargeGCDColors

/-! The exact finite-width descent with mod-four-pure small-gcd terms. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

private theorem small_same {M N:ℝ} (pos:0<M) (nn:0≤N) (K D:ℕ) {a:ℕ→ℂ} (mono:Mono a) :
    (∑d∈range (D+1),pairForm M K (columns N) d a)≤(∑d∈Icc 1 D,Csame M N K d)*normSq (columns N) a := by
  have core:(Icc 1 D:Finset ℕ)⊆range (D+1):=fun i hi=>mem_range.mpr (by have := (mem_Icc.mp hi).2;omega)
  rw [←sum_subset (f:=fun d=>pairForm M K (columns N) d a) core (by
    intro i hi no;have up:=mem_range.mp hi
    have e:i=0:=by by_contra nz;apply no;exact mem_Icc.mpr ⟨by omega,by omega⟩
    subst i;exact zero_gcd nn M K a),sum_mul]
  exact sum_le_sum (fun d _=>control_same _ pos K d mono)

theorem lemma_two_same {ε:ℝ} (ep:0<ε):∃A:ℝ,1≤A ∧ ∀(M N:ℝ)(K D:ℕ),0<M→0≤N→0<D→
    ∃y:ℝ,0≤y ∧ y≤N/D ∧ B M N K≤A*N^ε*B M y K+2*∑d∈Icc 1 D,Csame M N K d := by
  obtain ⟨A,pA,τbound⟩:=divisor_power ep
  let H:=max 1 (A*2^ε)
  have one:1≤H:=le_max_left ..
  refine ⟨2*H,by linarith,?_⟩
  intro M N K D pm nn dp
  obtain ⟨y,yn,yl,major⟩:=choose_scale (M:=M) nn K D ⌊2*N⌋₊ dp
  let S:=columns N
  let small:=∑d∈Icc 1 D,Csame M N K d
  have bn:=B_nonnegative y pm K
  have monoRow (a:ℕ→ℂ) (single:Mono a) :
      rowForm M K S a ≤ (H*N^ε*B M y K+small)*normSq S a := by
    have raw:=raw_descent pm nn K D major a
    have loss: (∑n∈S,τ n^2*‖a n‖^2)≤(H*N^ε)*normSq S a := by
      rw [normSq,mul_sum];apply sum_le_sum;intro n hn
      obtain ⟨bounds,_,sf⟩:=(mem_columns nn).mp hn
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc _≤A*(n:ℝ)^ε:=τbound n sf
           _≤A*(2*N)^ε:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) bounds.2 ep.le) pA.le
           _≤_:=by rw [Real.mul_rpow (by norm_num) nn,←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg nn _)
    have lo: (∑d∈range (D+1),pairForm M K S d a)≤small*normSq S a:=small_same pm nn K D single
    exact (raw.trans (add_le_add lo (mul_le_mul_of_nonneg_left loss bn))).trans_eq (by ring)
  refine ⟨y,yn,yl,?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  change rowForm M K S a/normSq S a≤2*H*N^ε*B M y K+2*small
  have h:= (split_gaussian pm nn K a).trans (mul_le_mul_of_nonneg_left
    (add_le_add (monoRow (mask 1 a) (mono_mask (Or.inl rfl) a)) (monoRow (mask 3 a) (mono_mask (Or.inr rfl) a))) (by norm_num))
  rw [←mul_add,mask_energy nn] at h
  rcases (sum_nonneg (s:=S) (fun i _=>sq_nonneg ‖a i‖)).eq_or_lt with z|p
  · change 0=normSq S a at z;rw [←z,div_zero]
    have cn:0≤small:=sum_nonneg (fun d _=>Csame_nonnegative N pm K d)
    have hu:0≤H:=le_trans zero_le_one one
    positivity
  · change 0<normSq S a at p;apply (div_le_iff₀ p).mpr;exact h.trans_eq (by ring)

end QuadraticLargeSieve.HeathBrownDyadic.Wide
