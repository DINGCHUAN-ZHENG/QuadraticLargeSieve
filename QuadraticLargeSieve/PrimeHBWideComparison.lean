import QuadraticLargeSieve.PrimeHBLargeGCDControls
import QuadraticLargeSieve.PrimeHeathBrownNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit Gaussian mass and comparison of the actual positive wide
operator with the dyadic odd squarefree operator. -/
noncomputable section
open Finset Set Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

set_option maxHeartbeats 1200000
theorem weight_mass {M:ℝ} (p:0<M) (K:ℕ) :
    (∑'m:Positive,weight M K m) ≤ Real.exp 1 * M := by
  let r:=M/(M+1)
  have r0:0≤r:=by dsimp [r];positivity
  have r1:r<1:=(div_lt_one (by positivity)).mpr (by linarith)
  have point (k:ℕ):weight M K (posNat k) ≤ Real.exp 1 *r*r^k := by
    have env (x:ℝ) : -π*x^2≤1-x := by
      have l:1≤π:=by linarith [Real.pi_gt_three]
      nlinarith only [mul_le_mul_of_nonneg_right l (sq_nonneg x),sq_nonneg (x-1/2),sq_nonneg (1/2:ℝ)]
    have l:Real.exp (-(1/M)) ≤ r := by
      rw [Real.exp_neg]
      have hb:=Real.add_one_le_exp (1/M)
      have m1:0<M+1:=by positivity
      apply (le_div_iff₀ m1).mpr
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have :=mul_le_mul_of_nonneg_left hb p.le
      field_simp [p.ne'] at this ⊢
      linarith
    have upper:G M (posNat k).val ≤ Real.exp 1*r*r^k := by
      unfold G
      apply (Real.exp_le_exp.mpr (env _)).trans
      change Real.exp (1-((k+1:ℕ):ℝ)/M) ≤ _
      rw [show 1-((k+1:ℕ):ℝ)/M = 1 + ((k+1:ℕ):ℝ)*(-(1/M)) by push_cast;ring,Real.exp_add,Real.exp_nat_mul,pow_succ]
      calc _ ≤ Real.exp 1 * (r^k*r) := by gcongr
           _ = _ := by ring
    unfold weight;split_ifs
    · exact upper
    · positivity
  have G:Summable (fun k:ℕ=>Real.exp 1*r*r^k) := (summable_geometric_of_lt_one r0 r1).mul_left _
  rw [←posNat.tsum_eq (weight M K)]
  apply (Summable.tsum_le_tsum point ((posNat.summable_iff).mpr (weight_summable p K)) G).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one r0 r1]
  dsimp [r];field_simp;ring

theorem column_count {N:ℝ} (nn:0≤N) : ((columns N).card:ℝ)≤2*N := by
  have sub:columns N ⊆ Finset.Icc 1 ⌊2*N⌋₊:=by
    intro i hi;have h:=(mem_columns nn).mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h.2.2.ne_zero,(Nat.le_floor_iff (by positivity)).mpr h.1.2⟩
  have c:=Finset.card_le_card sub
  simp at c
  exact (by exact_mod_cast c:((columns N).card:ℝ)≤⌊2*N⌋₊).trans (Nat.floor_le (by positivity))

theorem gaussian_trivial {M N:ℝ} (mp:0<M) (nn:0≤N) (K:ℕ) :
    B M N K≤2*Real.exp 1*M*N := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨a,rfl⟩
  change rowForm M K (columns N) a / normSq (columns N) a ≤ _
  have e:0≤normSq (columns N) a:=sum_nonneg (fun _ _=>sq_nonneg _)
  have h:=form_bound mp K (columns N) a (F:=fun m=>‖transpose (columns N) a m.val‖^2) (by
    intro m;rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr (row_le _ _ m))
  have caple:cap M K (columns N)≤2*Real.exp 1*M*N:=by
    calc _ ≤ (Real.exp 1*M)*(2*N) := mul_le_mul (weight_mass mp K) (column_count nn) (by positivity) (by positivity)
         _ = _ := by ring
  rcases e.eq_or_lt with z|p
  · rw [←z,div_zero];positivity
  · exact (div_le_iff₀ p).mpr (h.trans (mul_le_mul_of_nonneg_right caple e))

theorem integer_columns (N:ℕ) : columns (N:ℝ)=block N := by
  ext n
  rw [mem_columns (Nat.cast_nonneg N)]
  simp only [block,oddSquarefree,Finset.mem_filter,Finset.mem_Icc]
  push_cast
  constructor
  · rintro ⟨⟨lt,le⟩,od,sq⟩
    exact ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr sq.ne_zero,by exact_mod_cast le⟩,od,sq⟩,by exact_mod_cast lt⟩
  · rintro ⟨⟨⟨_,le⟩,od,sq⟩,lt⟩
    exact ⟨⟨by exact_mod_cast lt,by exact_mod_cast le⟩,od,sq⟩

private theorem row_lower {M K:ℕ} (p:0<M) (km:K≤M) (m:Positive) (hm:m.val∈block M) :
    1 ≤ Real.exp (4*π)*weight (M:ℝ) K m := by
  have s:=(integer_columns M ▸ hm : m.val∈columns (M:ℝ))
  obtain ⟨⟨lo,hi⟩,_,sf⟩:= (mem_columns (Nat.cast_nonneg M)).mp s
  have mp:0<(M:ℝ):=by exact_mod_cast p
  have t:K<core m:=by rw [(core_fixed sf).1];exact km.trans_lt (by exact_mod_cast lo)
  rw [weight,if_pos t,G,←Real.exp_add,←Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have a:0≤(m.val:ℝ)/M:=by positivity
  have b:(m.val:ℝ)/M≤2:=(div_le_iff₀ mp).mpr hi
  have c:=pow_le_pow_left₀ a b 2
  nlinarith only [mul_le_mul_of_nonneg_left c Real.pi_pos.le]

theorem dyadic_le_gaussian {M N K:ℕ} (mp:0<M) (km:K≤M) :
    HeathBrownDyadic.B M N≤(2*Real.exp (4*π))*B M N K := by
  have rp:0<(M:ℝ):=by exact_mod_cast mp
  have bn:=B_nonnegative (N:ℝ) rp K
  apply B_le M N (by positivity);intro a
  have odd (L i:ℕ) (hi:i∈block L):Odd i:=(mem_filter.mp (mem_filter.mp hi).1).2.1
  have partialBound (v:ℕ→ℂ): normSq (block M) (transpose (block N) v) ≤ Real.exp (4*π)*rowForm M K (columns N) v := by
    rw [integer_columns]
    let j (i:(block M)) : Positive := ⟨i.val,Nat.zero_lt_of_lt ((mem_filter.mp i.2).2)⟩
    have inject:Function.Injective j:=fun _ _ eq=>Subtype.ext (congrArg (fun z:Positive=>z.val) eq)
    let F (m:Positive) := weight (M:ℝ) K m * ‖transpose (block N) v m.val‖^2
    have fzero (i):0≤F i:=mul_nonneg (weight_nonneg ..) (sq_nonneg _)
    have part:= (row_summable rp K (block N) v).sum_le_tsum ((Finset.univ : Finset (block M)).image j) (fun m _=>fzero m)
    change (∑m∈Finset.univ.image j,F m)≤rowForm M K (block N) v at part
    rw [sum_image (fun _ _ _ _ h=>inject h)] at part
    calc normSq (block M) (transpose (block N) v) = ∑i:(block M),‖transpose (block N) v i.val‖^2 := (Finset.sum_attach ..).symm
         _ ≤ ∑i:(block M),Real.exp (4*π)*F (j i) := by
           apply sum_le_sum;intro i _
           simpa only [F, mul_assoc,one_mul] using mul_le_mul_of_nonneg_right (row_lower mp km (j i) i.property) (sq_nonneg (‖transpose (block N) v i.val‖))
         _ ≤ _ := by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left part (Real.exp_pos _).le
  have g (v:ℕ→ℂ):normSq (block M) (transpose (block N) v) ≤ (Real.exp (4*π)*B M N K)*normSq (block N) v:=by
    have t:=mul_le_mul_of_nonneg_left (control_B (N:ℝ) rp K v) (Real.exp_pos (4*π)).le
    rw [integer_columns N] at t
    have hh:=partialBound v
    rw [integer_columns N] at hh
    exact hh.trans (t.trans_eq (by ring))
  have h:= (reciprocity _ _ (odd M) (odd N) a).trans (add_le_add (g a) (g (twist a)))
  rw [twist_norm] at h;exact h.trans_eq (by ring)
end QuadraticLargeSieve.HeathBrownDyadic.Wide
