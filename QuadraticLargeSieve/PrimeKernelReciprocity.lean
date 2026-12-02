import QuadraticLargeSieve.PrimeKernelGaussian

/-! A reciprocal identity and uniform remainder for the true large-squarefree-
kernel truncation of a two-prime Gaussian character sum. -/
noncomputable section
open Finset Function Filter Set
namespace QuadraticLargeSieve.HeathBrownDyadic

def smallCores (K:ℕ):Finset SquarefreePositive:= (Finset.Icc 1 K).subtype Squarefree
def tailMass (p q:ℕ) (M:ℝ) (K:ℕ):ℝ:=∑'s:{b:SquarefreePositive // b∉smallCores K},rowTerm p q M s.val

theorem mem_small {b:SquarefreePositive} {K:ℕ} : b∈smallCores K ↔ b.val≤K:=by
  rw [smallCores,Finset.mem_subtype,Finset.mem_Icc];exact and_iff_right (Nat.pos_of_ne_zero b.2.ne_zero)

theorem row_sum {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (hp:p%4=1) (hq:q%4=1) {M:ℝ} (m:0<M):
    Summable (rowTerm p q M):=by
  have s:Summable (fun z:SquarefreePositive×Positive=>positiveTerm p q M (multiply z)):=(pos_summable p q m).comp_injective kernelEquiv.injective
  exact s.prod.congr (kernel_row hp hq m)

theorem low_add_tail {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (hp:p%4=1) (hq:q%4=1) {M:ℝ} (m:0<M) (K:ℕ):
    (∑b∈smallCores K,rowTerm p q M b)+tailMass p q M K=sourceMass p q M:=by
  rw [kernel_mass hp hq m];exact (row_sum hp hq m).sum_add_tsum_subtype_compl (smallCores K)

def tailEquiv (K:ℕ):({b:SquarefreePositive // b∉smallCores K}×Positive)≃{x:Positive // K<core x}:={
    toFun:=fun z=>⟨multiply (z.1.val,z.2),by
      rw [(core_mul z.1.val.2 z.2.2).1];exact lt_of_not_ge (fun h=>z.1.property (mem_small.mpr h))⟩
    invFun:=fun s=>(⟨(kernelEquiv.symm s.val).1,fun h=>not_le_of_gt s.property (mem_small.mp h)⟩,(kernelEquiv.symm s.val).2)
    left_inv:=fun z=>by
      apply Prod.ext
      · apply Subtype.ext;exact congrArg Prod.fst (kernelEquiv.symm_apply_apply (z.1.val,z.2))
      · change (kernelEquiv.symm (kernelEquiv (z.1.val,z.2))).2=z.2
        exact congrArg (fun t:SquarefreePositive×Positive=>t.2) (kernelEquiv.symm_apply_apply _)
    right_inv:=fun s=>Subtype.ext (kernelEquiv.apply_symm_apply s.val)}

theorem tail_source {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (hp:p%4=1) (hq:q%4=1) {M:ℝ} (m:0<M) (K:ℕ):
    tailMass p q M K=∑'s:{x:Positive // K<core x},positiveTerm p q M s.val := by
  classical
  let F (x:Positive):=if K<core x then positiveTerm p q M x else 0
  have fs:Summable F:=by
    apply Summable.of_norm_bounded (pos_summable p q m).norm
    intro x;by_cases h:K<core x <;> simp [F,h]
  have prod:Summable (fun z:SquarefreePositive×Positive=>F (multiply z)):=fs.comp_injective kernelEquiv.injective
  have src:(∑'s:{x:Positive // K<core x},positiveTerm p q M s.val)=∑'x,F x:=by
    change (∑'s:↑{x:Positive|K<core x},positiveTerm p q M s.val)=_
    simpa only [F,Set.indicator_apply,Set.mem_setOf_eq] using _root_.tsum_subtype {x:Positive|K<core x} (positiveTerm p q M)
  have out : tailMass p q M K=∑'b:SquarefreePositive,if b∉smallCores K then rowTerm p q M b else 0:=by
    change (∑'s:↑{b:SquarefreePositive|b∉smallCores K},rowTerm p q M s.val)=_
    simpa only [Set.indicator_apply,Set.mem_setOf_eq] using _root_.tsum_subtype {b:SquarefreePositive|b∉smallCores K} (rowTerm p q M)
  rw [src,out,quadratic_core_sum F,prod.tsum_prod];apply tsum_congr;intro b
  have term (j:Positive):F (multiply (b,j))=if K<b.val then positiveTerm p q M (multiply (b,j)) else 0:=by
    dsimp only [F];rw [(core_mul b.2 j.2).1]
  by_cases low:b∈smallCores K
  · have h:=not_lt_of_ge (mem_small.mp low);simp only [low,not_true_eq_false,if_false,term,h,tsum_zero]
  · have h:=lt_of_not_ge (fun z=>low (mem_small.mpr z));simp only [low,not_false_eq_true,if_true,term,h]
    exact (kernel_row hp hq m b).symm

theorem sheet_scale {B Q M:ℝ} (b:0<B) (q:0<Q) (m:0<M):
    Real.sqrt (B/(Q/M))=(M/Real.sqrt Q)*Real.sqrt (B/M):=by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,div_pow,Real.sq_sqrt q.le,Real.sq_sqrt (by positivity)]
  field_simp

theorem row_reciprocity {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    {M:ℝ} (m:0<M) (b:SquarefreePositive) :
    let Q:=(p:ℝ)*q
    let A:=M/Real.sqrt Q
    |A*rowTerm p q (Q/M) b-rowTerm p q M b|≤2*(A+1):=by
  have pp:0<p:=(Fact.out:p.Prime).pos;have qp:0<q:=(Fact.out:q.Prime).pos
  let Q:=(p:ℝ)*q;let A:=M/Real.sqrt Q;let r:=Real.sqrt (b.val/M)
  have x:0<Q:=mul_pos (by exact_mod_cast pp) (by exact_mod_cast qp)
  have bb:0<(b.val:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero b.2.ne_zero
  have eq:=sheet_scale bb x m
  have est:=main_cancel pp qp cop (show 0<A from div_pos m (Real.sqrt_pos.mpr x)) (show 0<r from Real.sqrt_pos.mpr (div_pos bb m))
  change |A*(J p q b.val*goodCofactors p q (Real.sqrt (b.val/(Q/M))))-J p q b.val*goodCofactors p q r|≤_
  rw [eq,show A*(J p q b.val*goodCofactors p q (A*r))-J p q b.val*goodCofactors p q r=
      J p q b.val*(A*goodCofactors p q (A*r)-goodCofactors p q r) by ring,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (J_le ..)).trans est

theorem tail_reciprocity {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    (hp:p%4=1) (hq:q%4=1) {M:ℝ} (m:0<M) (K:ℕ) :
    let Q:=(p:ℝ)*q
    let A:=M/Real.sqrt Q
    |tailMass p q M K-A*tailMass p q (Q/M) K|≤2*K*(A+1):=by
  let Q:=(p:ℝ)*q;let A:=M/Real.sqrt Q
  have x:0<Q:=mul_pos (by exact_mod_cast (Fact.out:p.Prime).pos) (by exact_mod_cast (Fact.out:q.Prime).pos)
  have g:=gaussian_pair cop hp hq m
  rw [source_half hp hq m,source_half hp hq (div_pos x m)] at g
  change 2*sourceMass p q M=A*(2*sourceMass p q (Q/M)) at g
  have gap:tailMass p q M K-A*tailMass p q (Q/M) K=∑b∈smallCores K,(A*rowTerm p q (Q/M) b-rowTerm p q M b):=by
    rw [sum_sub_distrib,←mul_sum];linarith only [g,low_add_tail hp hq m K,
      congrArg (fun t:ℝ=>A*t) (low_add_tail hp hq (div_pos x m) K)]
  change |tailMass p q M K-A*tailMass p q (Q/M) K|≤_
  rw [gap]
  calc _≤∑b∈smallCores K,|A*rowTerm p q (Q/M) b-rowTerm p q M b|:=abs_sum_le_sum_abs _ _
       _≤∑_b∈smallCores K,2*(A+1):=sum_le_sum (fun b _=>row_reciprocity cop m b)
       _≤_:=by
         have c : (smallCores K).card≤K:=by simpa [smallCores,Nat.card_Icc] using card_filter_le (Finset.Icc 1 K) Squarefree
         simp only [sum_const,nsmul_eq_mul]
         have nn:0≤2*(A+1):=by dsimp [A];positivity
         have cr : ((smallCores K).card:ℝ)≤(K:ℝ):=by exact_mod_cast c
         change _≤2*(K:ℝ)*(A+1)
         apply (mul_le_mul_of_nonneg_right cr nn).trans_eq;ring
end QuadraticLargeSieve.HeathBrownDyadic
