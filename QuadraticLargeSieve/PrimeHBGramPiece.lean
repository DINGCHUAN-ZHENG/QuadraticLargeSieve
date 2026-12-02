import QuadraticLargeSieve.PrimeHBGramCutoff
import QuadraticLargeSieve.PrimeHBGramMass

/-! Each nonempty divisor pair has two explicit contracted cutoffs.
Their two true operator costs control the restricted absolute Gram sum. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

private theorem contracted_set {P:Finset ℕ} {N h i D:ℕ} (orig:P⊆block N) (dpos:0<D)
    (lo:D ≤ i) (hpos:0<h) (all:∀n∈P,h*i∣n) : quotientSet P (h*i) ⊆ oddSquarefree (2*N/D):=by
  intro j hj
  obtain ⟨odd,sf,_,le⟩:=quotient_block orig all j hj
  have hi:i ≤ h*i:=by simpa using Nat.mul_le_mul_right i hpos
  have up:j≤2*N/D:=(Nat.le_div_iff_mul_le dpos).mpr (by simpa [mul_comm] using (Nat.mul_le_mul_right j (lo.trans hi)).trans le)
  simp only [oddSquarefree,mem_filter,mem_Icc]
  exact ⟨⟨Nat.pos_of_ne_zero sf.ne_zero,up⟩,odd,sf⟩

def bare (P Q:Finset ℕ) (a c:ℕ→ℂ) (b:ℕ):ℂ:=
  ∑n∈P,∑m∈Q,a n*c m*symbol b (n*m)

private theorem bare_eq (P Q:Finset ℕ) (a c:ℕ→ℂ) (b:ℕ) (pn:∀i∈P,i≠0) (qn:∀j∈Q,j≠0):
    bare P Q a c b=transpose P a b*transpose Q c b:=by
  unfold bare transpose;rw [sum_mul];apply sum_congr rfl;intro i hi
  rw [mul_sum];apply sum_congr rfl;intro j hj
  rw [jacobi_right _ _ _ (pn i hi) (qn j hj)];ring

theorem piece_cost {M N L D E d h:ℕ} {S P Q:Finset ℕ} {u:ℕ×ℕ} (rows:RowWindow S M)
    (p:P⊆block N) (q:Q⊆block L) (dp:0<D) (ep:0<E) (dl:D≤u.1) (el:E≤u.2) (fac:u∈factors d)
    (a c:ℕ→ℂ):
    (∑b∈S,‖bare (strip P d u.1 h) (strip Q d u.2 h) a c b‖)≤
      Real.sqrt (budget M (2*N/D))*Real.sqrt (budget M (2*L/E))*
        (Real.sqrt (mass P a h u.1)*Real.sqrt (mass Q c h u.2)):=by
  let U:=strip P d u.1 h
  let V:=strip Q d u.2 h
  have zero:0≤Real.sqrt (budget M (2*N/D))*Real.sqrt (budget M (2*L/E))*
        (Real.sqrt (mass P a h u.1)*Real.sqrt (mass Q c h u.2)):=by positivity
  rcases U.eq_empty_or_nonempty with empty|⟨i,hi⟩
  · change (∑b∈S,‖bare U V a c b‖)≤_;simpa [empty,bare] using zero
  rcases V.eq_empty_or_nonempty with empty|⟨j,hj⟩
  · change (∑b∈S,‖bare U V a c b‖)≤_;simpa [empty,bare] using zero
  have uf:U⊆block N:=(filter_subset ..).trans p
  have vf:V⊆block L:=(filter_subset ..).trans q
  have un:∀i∈U,i≠0:=fun i hi=>Nat.ne_zero_of_lt (block_mem_exact.mp (uf hi)).1
  have vn:∀j∈V,j≠0:=fun j hj=>Nat.ne_zero_of_lt (block_mem_exact.mp (vf hj)).1
  have hp:0<h:=Nat.pos_of_dvd_of_pos (mem_filter.mp hi).2.2 (Nat.pos_of_ne_zero (un i hi))
  have all1:∀z∈U,h*u.1∣z:=fun _ z=>(strip_dvd fac z hj).1
  have all2:∀z∈V,h*u.2∣z:=fun _ z=>(strip_dvd fac hi z).2
  have A:=(contracted_transpose rows (mul_ne_zero hp.ne' (dp.trans_le dl).ne') all1 un (contracted_set uf dp dl hp all1) a).trans
    (mul_le_mul_of_nonneg_left (strip_mass P a d u.1 h) (budget_nonnegative ..))
  have B':=(contracted_transpose rows (mul_ne_zero hp.ne' (ep.trans_le el).ne') all2 vn (contracted_set vf ep el hp all2) c).trans
    (mul_le_mul_of_nonneg_left (strip_mass Q c d u.2 h) (budget_nonnegative ..))
  change (∑b∈S,‖bare U V a c b‖)≤_
  simp_rw [fun b=>bare_eq U V a c b un vn,norm_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
  apply (mul_le_mul (Real.sqrt_le_sqrt A) (Real.sqrt_le_sqrt B') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul (budget_nonnegative ..),Real.sqrt_mul (budget_nonnegative ..)];ring

end QuadraticLargeSieve.HeathBrownDyadic.Separate
