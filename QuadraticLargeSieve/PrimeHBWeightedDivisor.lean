import QuadraticLargeSieve.PrimeHBCoprimeGram
import QuadraticLargeSieve.PrimeQuarticBounds

/-! Heath-Brown's actual doubly restricted divisor sum with its
unseparated smooth weight. The real row scale may depend on both the
outer divisor and the squarefree Jacobi numerator. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

def weightedRow (P Q J K:Finset ℕ) (a c:ℕ→ℂ) (d b:ℕ) (F:ℝ→ℂ) (r u v:ℝ):ℂ:=
  ∑n∈P,∑m∈Q,if admissible d J K n m then
    (a n*c m*symbol b (n*m))*F (r+u*Real.log n+v*Real.log m) else 0

theorem weighted_divisor_bound {M N L lo hi:ℕ} {S P Q:Finset ℕ} (rows:RowWindow S M) (p:P⊆block N) (q:Q⊆block L)
    (pn:0<N) (pl:0<L) (D J K:Finset ℕ) (dn:∀d∈D,d≠0) (dp:0<lo) (ep:0<hi)
    (dl:∀i∈J,lo ≤ i) (el:∀j∈K,hi≤j) (a c:ℕ→ℂ) {F:ℝ→ℂ} {C:ℝ} (weight:SmoothWeight F C)
    (r:ℕ→ℕ→ℝ) (u v:ℝ):
    (∑d∈D,∑b∈S,‖weightedRow P Q J K a c d b F (r d b) u v‖)≤
      C*(1+|u| * Real.log 2)*(1+|v| * Real.log 2)*gramCost M N L lo hi J K P Q a c:=by
  classical
  let G:ℕ×ℕ→ℕ×ℕ→ℂ:=fun w t=>if admissible w.1 J K t.1 t.2 then a t.1*c t.2*symbol w.2 (t.1*t.2) else 0
  let T:=P×ˢQ
  let n (t:ℕ×ℕ):=t.1-N
  let l (t:ℕ×ℕ):=t.2-L
  let x (i:ℕ):=u*Real.log ((N:ℝ)+i)
  let y (i:ℕ):=v*Real.log ((L:ℝ)+i)
  have pi (i:ℕ) (hi:i∈P): N < i ∧ i ≤ 2*N:=⟨(block_mem_exact.mp (p hi)).1,(block_mem_exact.mp (p hi)).2.1⟩
  have qi (j:ℕ) (hj:j∈Q): L < j ∧ j ≤ 2*L:=⟨(block_mem_exact.mp (q hj)).1,(block_mem_exact.mp (q hj)).2.1⟩
  have nm (t:ℕ×ℕ) (ht:t∈T):n t≤N:=by have w:=pi _ (mem_product.mp ht).1;dsimp [n];omega
  have lm (t:ℕ×ℕ) (ht:t∈T):l t≤L:=by have w:=qi _ (mem_product.mp ht).2;dsimp [l];omega
  have eq (d b:ℕ): (∑t∈T,G (d,b) t*F (r d b+x (n t)+y (l t)))=weightedRow P Q J K a c d b F (r d b) u v:=by
    rw [Finset.sum_product];apply sum_congr rfl;intro i hit;apply sum_congr rfl;intro j hj
    have h1:(N:ℝ)+((i-N:ℕ):ℝ)=i:=by rw [Nat.cast_sub (pi _ hit).1.le];ring
    have h2:(L:ℝ)+((j-L:ℕ):ℝ)=j:=by rw [Nat.cast_sub (qi _ hj).1.le];ring
    simp [G,n,l,x,y,h1,h2,ite_mul]
  have box (i:ℕ) (_:i≤N) (j:ℕ) (_:j≤L): (∑w∈D×ˢS,‖cutSum T n l G w i j‖)≤gramCost M N L lo hi J K P Q a c:=by
    let P':=P.filter (fun k=>i≤k-N)
    let Q':=Q.filter (fun k=>j≤k-L)
    have cut (d b:ℕ):cutSum T n l G (d,b) i j=restrictedRow P' Q' J K a c d b:=by
      simp only [cutSum,T,n,l,G,sum_product,restrictedRow,P',Q',sum_filter]
      apply sum_congr rfl;intro k _
      by_cases h:i≤k-N <;> simp [h]
    rw [sum_product];simp_rw [cut]
    apply (restricted_bound rows (Subset.trans (filter_subset ..) p) (Subset.trans (filter_subset ..) q)
      D J K dn dp ep dl el a c).trans
    unfold gramCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (tau_mono (filter_subset ..) _) (Nat.cast_nonneg _))
    · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (tau_mono (filter_subset ..) _) (Nat.cast_nonneg _))
  have H:=weighted_rows (D×ˢS) T n l G (fun w=>r w.1 w.2) weight x y nm lm box
  rw [sum_product] at H;simp_rw [eq] at H
  rw [show (∑i∈range (N+1),step x i)=_ from dyadic_variation u pn,
    show (∑j∈range (L+1),step y j)=_ from dyadic_variation v pl] at H
  exact H

end QuadraticLargeSieve.HeathBrownDyadic.Separate
