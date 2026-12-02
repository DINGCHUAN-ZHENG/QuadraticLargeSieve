import QuadraticLargeSieve.PrimeHeathBrownWeightSeparation
import QuadraticLargeSieve.PrimeHBGramRectangle

/-! The compact separation estimate applied to the actual Jacobi Gram
matrix with two possibly distinct dyadic denominator windows. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

theorem dyadic_variation (u:ℝ) {N:ℕ} (p:0<N):
    (∑i∈range (N+1),step (fun j=>u*Real.log ((N:ℝ)+j)) i)=1+|u| * Real.log 2:=by
  rw [variation u p,show (N:ℝ)+N=2*N by ring,Real.log_mul (by norm_num) (by positivity)]
  ring

def pairKernel (a c:ℕ→ℂ) (d e:ℕ) (m:ℕ) (v:ℕ×ℕ):ℂ:=a v.1*c v.2*symbol m ((d*v.1)*(e*v.2))

theorem weighted_gram {M N L:ℕ} {S P Q:Finset ℕ} (rows:S⊆block M) (p:P⊆block N) (q:Q⊆block L)
    (pn:0<N) (pl:0<L) (a c:ℕ→ℂ) (d e:ℕ) (hd:d≠0) (he:e≠0)
    {F:ℝ→ℂ} {C:ℝ} (weight:SmoothWeight F C) (r:ℕ→ℝ) (u v:ℝ):
    (∑b∈S,‖∑i∈P,∑j∈Q,a i*c j*symbol b ((d*i)*(e*j))*
      F (r b+u*Real.log i+v*Real.log j)‖)≤
    C*(1+|u| * Real.log 2)*(1+|v| * Real.log 2)*
      (Real.sqrt (2*B M N*normSq P a)*Real.sqrt (2*B M L*normSq Q c)):=by
  classical
  let T:=P×ˢQ
  let n (t:ℕ×ℕ):=t.1-N
  let l (t:ℕ×ℕ):=t.2-L
  let x (i:ℕ):=u*Real.log ((N:ℝ)+i)
  let y (i:ℕ):=v*Real.log ((L:ℝ)+i)
  let K:=pairKernel a c d e
  have pi (i:ℕ) (hi:i∈P): N < i ∧ i ≤ 2*N:=
    ⟨(block_mem_exact.mp (p hi)).1,(block_mem_exact.mp (p hi)).2.1⟩
  have qi (j:ℕ) (hj:j∈Q): L < j ∧ j ≤ 2*L:=
    ⟨(block_mem_exact.mp (q hj)).1,(block_mem_exact.mp (q hj)).2.1⟩
  have nm (t:ℕ×ℕ) (ht:t∈T):n t≤N:=by have w:=pi _ (mem_product.mp ht).1;dsimp [n];omega
  have lm (t:ℕ×ℕ) (ht:t∈T):l t≤L:=by have w:=qi _ (mem_product.mp ht).2;dsimp [l];omega
  have eq (b:ℕ): (∑t∈T,K b t*F (r b+x (n t)+y (l t)))=∑i∈P,∑j∈Q,
      a i*c j*symbol b ((d*i)*(e*j))*F (r b+u*Real.log i+v*Real.log j):=by
    rw [Finset.sum_product];apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
    have h1:(N:ℝ)+((i-N:ℕ):ℝ)=i:=by rw [Nat.cast_sub (pi _ hi).1.le];ring
    have h2:(L:ℝ)+((j-L:ℕ):ℝ)=j:=by rw [Nat.cast_sub (qi _ hj).1.le];ring
    simp [K,pairKernel,n,l,x,y,h1,h2]
  have box (i:ℕ) (_:i≤N) (j:ℕ) (_:j≤L): (∑b∈S,‖cutSum T n l K b i j‖)≤
      Real.sqrt (2*B M N*normSq P a)*Real.sqrt (2*B M L*normSq Q c):=by
    let P':=P.filter (fun k=>i≤k-N)
    let Q':=Q.filter (fun k=>j≤k-L)
    have cut (b:ℕ):cutSum T n l K b i j=gram P' Q' a c d e b:=by
      simp only [cutSum,T,n,l,K,pairKernel,sum_product,gram,P',Q',sum_filter]
      apply sum_congr rfl;intro k _
      by_cases h:i≤k-N <;> simp [h]
    simp_rw [cut]
    apply (gram_bound rows (Subset.trans (filter_subset ..) p) (Subset.trans (filter_subset ..) q) a c d e hd he).trans
    exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (energy_subset (filter_subset ..) _) (mul_nonneg (by norm_num) (B_nonneg M N))))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (energy_subset (filter_subset ..) _) (mul_nonneg (by norm_num) (B_nonneg M L))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have H:=weighted_rows S T n l K r weight x y nm lm box
  simp_rw [eq] at H
  rw [show (∑i∈range (N+1),step x i)=_ from dyadic_variation u pn,
    show (∑j∈range (L+1),step y j)=_ from dyadic_variation v pl] at H
  exact H

end QuadraticLargeSieve.HeathBrownDyadic.Separate
