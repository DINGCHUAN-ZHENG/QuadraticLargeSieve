import QuadraticLargeSieve.PrimeDyadicBins
/-! A dyadic bound controls every partial interval, with unmodified
complex coefficient norms. The unit row and column use the elementary
Jacobi bound separately. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic
theorem energy_nonneg (s:Finset ℕ) (a:ℕ→ℂ):0≤normSq s a:=sum_nonneg (fun _ _=>sq_nonneg _)
theorem energy_subset {s t:Finset ℕ} (h:s⊆t) (a:ℕ→ℂ):normSq s a≤normSq t a:=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>sq_nonneg _)
private def mask (t:Finset ℕ) (a:ℕ→ℂ) (i:ℕ):ℂ:=if i∈t then a i else 0

theorem submatrix {M N:ℕ} {s t:Finset ℕ} (hs:s⊆block M) (ht:t⊆block N) (a:ℕ→ℂ):
    normSq s (transform t a)≤B M N*normSq t a:=by
  let b:=mask t a
  have set_eq:(block N).filter (fun j=>j∈t)=t:=by ext j;simp only [mem_filter];exact ⟨And.right,fun h=>⟨ht h,h⟩⟩
  have row:transform (block N) b=transform t a:=by
    funext m;simp only [b,mask,transform,ite_mul,zero_mul,←sum_filter,set_eq]
  have col:normSq (block N) b=normSq t a:=by
    unfold normSq;simp_rw [b,mask,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide:2≠0),←sum_filter,set_eq]
  have q:=controls M N b
  rw [row,col] at q;exact (energy_subset hs _).trans q

theorem piece_estimate (δ C:ℝ) (d:0≤δ) (c:1≤C)
    (hb:∀M N:ℕ,0<M→0<N→B M N≤C*((M:ℝ)*N)^δ*((M:ℝ)+N))
    {M N:ℕ} (pm:0<M) (pn:0<N) (i j:ℕ) (a:ℕ→ℂ):
    normSq (piece M i) (transform (piece N j) a)≤
      C*((M:ℝ)*N)^δ*((M:ℝ)+N)*normSq (piece N j) a:=by
  have m:1≤(M:ℝ):=by exact_mod_cast pm
  have n:1≤(N:ℝ):=by exact_mod_cast pn
  have u:1≤C*((M:ℝ)*N)^δ:=one_le_mul_of_one_le_of_one_le c (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le m n) d)
  have easy:(M:ℝ)+N≤C*((M:ℝ)*N)^δ*((M:ℝ)+N):=le_mul_of_one_le_left (by positivity) u
  have unit (q:ℕ):((piece q 0).card:ℝ)≤1:=by exact_mod_cast (by simpa using card_le_card (piece_zero (X:=q)) : (piece q 0).card≤1)
  cases i with
  | zero=>
    have e:((piece M 0).card:ℝ)*(piece N j).card≤N:=by
      calc _≤1*(N:ℝ):=mul_le_mul (unit M) (by exact_mod_cast piece_card N j) (by positivity) zero_le_one
           _=_:=one_mul _
    exact (naive _ _ a).trans (mul_le_mul_of_nonneg_right (e.trans (by linarith)) (energy_nonneg _ _))
  | succ i=>
    cases j with
    | zero=>
      have e:((piece M (i+1)).card:ℝ)*(piece N 0).card≤M:=by
        calc _≤(M:ℝ)*1:=mul_le_mul (by exact_mod_cast piece_card M (i+1)) (unit N) (by positivity) (by positivity)
             _=_:=mul_one _
      exact (naive _ _ a).trans (mul_le_mul_of_nonneg_right (e.trans (by linarith)) (energy_nonneg _ _))
    | succ j=>
      rcases (piece M (i+1)).eq_empty_or_nonempty with empty|non
      · rw [empty];simp only [normSq,sum_empty];positivity
      rcases (piece N (j+1)).eq_empty_or_nonempty with empty|non'
      · rw [empty];simp [normSq,transform]
      have p:0<2^i:=by positivity
      have q:0<2^j:=by positivity
      have e1:((2^i:ℕ):ℝ)≤M:=by exact_mod_cast nonempty_scale non
      have e2:((2^j:ℕ):ℝ)≤N:=by exact_mod_cast nonempty_scale non'
      have rhs:=hb (2^i) (2^j) p q
      have w:(((2^i:ℕ):ℝ)*(2^j:ℕ))^δ≤((M:ℝ)*N)^δ:=
        Real.rpow_le_rpow (by positivity) (mul_le_mul e1 e2 (by positivity) (by positivity)) d
      have mono:=mul_le_mul (mul_le_mul_of_nonneg_left w (by linarith:0≤C)) (add_le_add e1 e2) (by positivity) (by positivity)
      exact (submatrix (piece_block M i) (piece_block N j) a).trans
        (mul_le_mul_of_nonneg_right (rhs.trans mono) (energy_nonneg _ _))
end QuadraticLargeSieve.HeathBrownDyadic
