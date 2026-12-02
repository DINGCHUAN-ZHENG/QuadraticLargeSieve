import QuadraticLargeSieve.PrimeHBGramContraction
import QuadraticLargeSieve.PrimeHeathBrownDescent

/-! An explicit increasing envelope for the dyadic column scale. All
partial squarefree column sets up to the contracted cutoff are covered,
including the denominator 1. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

def envelope (M X:ℕ):ℝ:=max ((block M).card:ℝ)
  (max (X:ℝ) ((range (X+1)).sup' ⟨0,by simp⟩ (fun j=>B j M)))
def budget (M X:ℕ):ℝ:=(count X:ℝ)*envelope M X

theorem envelope_nonnegative (M X:ℕ):0≤envelope M X:=(Nat.cast_nonneg _).trans (le_max_left ..)
theorem budget_nonnegative (M X:ℕ):0≤budget M X:=mul_nonneg (Nat.cast_nonneg _) (envelope_nonnegative ..)
theorem B_envelope {M X j:ℕ} (h:j≤X):B j M≤envelope M X:=
  (le_sup' (fun j=>B j M) (mem_range.mpr (Nat.lt_succ_of_le h))).trans ((le_max_right ..).trans (le_max_right ..))

theorem cutoff_transpose {M X:ℕ} {S T:Finset ℕ} (hs:S⊆block M) (ht:T⊆oddSquarefree X) (a:ℕ→ℂ):
    normSq S (transpose T a)≤budget M X*normSq T a:=by
  apply transposition S T (budget M X) (budget_nonnegative ..)
  intro u
  apply (energy_subset ht _).trans
  have part (j:ℕ):normSq (piece X j) (transform S u)≤envelope M X*normSq S u:=by
    cases j with
    | zero=>
      have card0:(piece X 0).card≤1:=by simpa using card_le_card (piece_zero (X:=X))
      apply (naive (piece X 0) S u).trans
      apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
      have a:(#(piece X 0):ℝ)≤1:=by exact_mod_cast card0
      exact ((mul_le_of_le_one_left (Nat.cast_nonneg _) a).trans (by exact_mod_cast card_le_card hs)).trans
        (le_max_left ..)
    | succ j=>
      rcases (piece X (j+1)).eq_empty_or_nonempty with empty|non
      · rw [empty];simp only [normSq,sum_empty];exact mul_nonneg (envelope_nonnegative ..) (energy_nonneg ..)
      · exact (submatrix (piece_block X j) hs u).trans (mul_le_mul_of_nonneg_right (B_envelope (nonempty_scale non))
          (energy_nonneg ..))
  change (∑n∈oddSquarefree X,‖transform S u n‖^2)≤_
  rw [←piece_sum X]
  apply (sum_le_sum (fun j (_:j∈range (count X))=>part j)).trans_eq
  simp [budget,mul_assoc]

/-- The first bin consists of the genuine numerator 1, of nominal scale 1. -/
def RowWindow (S:Finset ℕ) (M:ℕ):Prop:=S⊆block M ∨ M=1 ∧ S⊆{1}

theorem row_lower {S:Finset ℕ} {M b:ℕ} (h:RowWindow S M) (hb:b∈S):M≤b:=by
  rcases h with a|⟨rfl,a⟩
  · exact (block_mem_exact.mp (a hb)).1.le
  · exact (mem_singleton.mp (a hb)).ge

theorem cutoff_all_rows {M X:ℕ} {S T:Finset ℕ} (rows:RowWindow S M) (cols:T⊆oddSquarefree X) (a:ℕ→ℂ):
    normSq S (transpose T a)≤budget M X*normSq T a:=by
  rcases rows with hs|⟨rfl,unit⟩
  · exact cutoff_transpose hs cols a
  · apply transposition S T (budget 1 X) (budget_nonnegative ..);intro u
    apply (naive T S u).trans;apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
    have sc:S.card≤1:=by simpa using card_le_card unit
    have tc:T.card≤X:=by
      have sub:T⊆Icc 1 X:=fun j hj=>mem_Icc.mpr ⟨(metadata (cols hj)).1,(metadata (cols hj)).2.1⟩
      simpa using card_le_card sub
    have x:(X:ℝ)≤envelope 1 X:=(le_max_left ..).trans (le_max_right ..)
    have one:1≤(count X:ℝ):=by exact_mod_cast (show 1≤count X by unfold count;omega)
    exact ((mul_le_of_le_one_right (Nat.cast_nonneg T.card) (by exact_mod_cast sc)).trans
      (by exact_mod_cast tc)).trans (x.trans (le_mul_of_one_le_left (envelope_nonnegative ..) one))

theorem contracted_transpose {M X:ℕ} {U S:Finset ℕ} (rows:RowWindow S M) {k:ℕ} (kn:k≠0)
    (all:∀n∈U,k∣n) (nz:∀n∈U,n≠0) (ht:quotientSet U k ⊆ oddSquarefree X) (a:ℕ→ℂ):
    normSq S (transpose U a)≤budget M X*normSq U a:=by
  let T:=quotientSet U k
  let b (j:ℕ):=a (k*j)
  have row (r:ℕ):transpose U a r=symbol r k*transpose T b r:=by
    simp only [transpose];rw [quotient_sum U k all,mul_sum]
    apply sum_congr rfl;intro j hj
    have jp:j≠0:=by
      obtain ⟨n,hn,rfl⟩:=mem_image.mp hj
      intro z;apply nz n hn;rw [←Nat.mul_div_cancel' (all n hn),z,mul_zero]
    rw [jacobi_right _ _ _ kn jp];dsimp only [b];ring
  have cols:normSq T b=normSq U a:=quotient_energy U k all _
  rw [←cols]
  apply LE.le.trans _ (cutoff_all_rows rows ht b)
  apply sum_le_sum;intro r _;rw [row,norm_mul]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
    (mul_le_of_le_one_left (norm_nonneg _) (jacobi_norm ..))

end QuadraticLargeSieve.HeathBrownDyadic.Separate
