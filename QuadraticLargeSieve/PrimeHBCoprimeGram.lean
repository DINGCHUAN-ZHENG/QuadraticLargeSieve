import QuadraticLargeSieve.PrimeHBGramGroup
import QuadraticLargeSieve.PrimeHBGramBudgetGrowth

/-! Bounds for the actual coprime pairs with a divisor of the product,
resolved according to the two genuine gcds with that divisor. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

def admissible (d:ℕ) (J K:Finset ℕ) (n m:ℕ):Prop:=
  n.Coprime m ∧ d∣n*m ∧ d.gcd n∈J ∧ d.gcd m∈K
instance (d:ℕ) (J K:Finset ℕ) (n m:ℕ):Decidable (admissible d J K n m):=by unfold admissible;infer_instance

def restrictedRow (P Q J K:Finset ℕ) (a c:ℕ→ℂ) (d b:ℕ):ℂ:=
  ∑n∈P,∑m∈Q,if admissible d J K n m then a n*c m*symbol b (n*m) else 0

theorem row_cells {H d:ℕ} (hd:d≠0) (P Q J K:Finset ℕ) (a c:ℕ→ℂ) (b:ℕ)
    (pn:∀n∈P,n≠0) (cap:∀n∈P,n≤H):
    restrictedRow P Q J K a c d b=
      ∑u∈cells d J K,cellValue P Q (range (H+1)) a c d u b:=by
  classical
  let F (n m:ℕ):ℂ:=if d.gcd n∈J ∧ d.gcd m∈K then a n*c m*symbol b (n*m) else 0
  have lhs:restrictedRow P Q J K a c d b=∑n∈P,∑m∈Q,if n.Coprime m ∧ d∣n*m then F n m else 0:=by
    apply sum_congr rfl;intro n _;apply sum_congr rfl;intro m _
    simp only [admissible,F,ite_and]
  rw [lhs,restricted_expansion hd P Q pn cap F]
  simp only [cells,sum_filter]
  apply sum_congr rfl;intro u _
  by_cases ok:u∈J×ˢK
  · rw [if_pos ok];apply sum_congr rfl;intro h _
    congr 1;apply sum_congr rfl;intro n hn;apply sum_congr rfl;intro m hm
    simp only [F,(mem_filter.mp hn).2.1,(mem_filter.mp hm).2.1,if_pos (mem_product.mp ok)]
  · rw [if_neg ok];apply sum_eq_zero;intro h _
    suffices z:(∑n∈strip P d u.1 h,∑m∈strip Q d u.2 h,F n m)=0 by rw [z,mul_zero]
    apply sum_eq_zero;intro n hn;apply sum_eq_zero;intro m hm
    simp only [F,(mem_filter.mp hn).2.1,(mem_filter.mp hm).2.1,if_neg (fun h=>ok (mem_product.mpr h))]

def tauEnergy (P:Finset ℕ) (a:ℕ→ℂ):ℝ:=∑n∈P,Wide.τ n^2*‖a n‖^2
theorem tau_mono {P Q:Finset ℕ} (t:P⊆Q) (a:ℕ→ℂ):tauEnergy P a≤tauEnergy Q a:=
  sum_le_sum_of_subset_of_nonneg t (fun _ _ _=>by positivity)

def gramCost (M N L lo hi:ℕ) (J K P Q:Finset ℕ) (a c:ℕ→ℂ):ℝ:=
  Real.sqrt (budget M (2*N/lo))*Real.sqrt (budget M (2*L/hi))*
        (Real.sqrt ((K.card:ℝ)*tauEnergy P a)*Real.sqrt ((J.card:ℝ)*tauEnergy Q c))

theorem restricted_bound {M N L lo hi:ℕ} {S P Q:Finset ℕ} (rows:RowWindow S M) (p:P⊆block N) (q:Q⊆block L)
    (D J K:Finset ℕ) (dn:∀d∈D,d≠0) (dp:0<lo) (ep:0<hi) (dl:∀i∈J,lo ≤ i) (el:∀j∈K,hi≤j) (a c:ℕ→ℂ):
    (∑d∈D,∑b∈S,‖restrictedRow P Q J K a c d b‖)≤gramCost M N L lo hi J K P Q a c:=by
  apply LE.le.trans _ (cell_group_bound rows p q D J K (range (2*N+1)) dp ep dl el a c)
  apply sum_le_sum;intro d hd;apply sum_le_sum;intro b _
  rw [row_cells (H:=2*N) (dn d hd) _ _ _ _ _ _ _ (fun n hn=>Nat.ne_zero_of_lt (block_mem_exact.mp (p hn)).1)
    (fun n hn=>(block_mem_exact.mp (p hn)).2.1)]

end QuadraticLargeSieve.HeathBrownDyadic.Separate
