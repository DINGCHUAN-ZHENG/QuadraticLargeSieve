import QuadraticLargeSieve.PrimeHBGramPiece

/-! The two divisor coordinates are grouped after their signs have
been removed. Every factor pair determines its original d uniquely. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

def cells (d:ℕ) (J K:Finset ℕ):Finset (ℕ×ℕ):=(factors d).filter (fun u=>u∈J×ˢK)

theorem cells_sum (D J K:Finset ℕ) (f:ℕ×ℕ→ℝ) (nn:∀u,0≤f u):
    (∑d∈D,∑u∈cells d J K,f u)≤∑u∈J×ˢK,f u:=by
  classical
  have pd:Set.Pairwise (D:Set ℕ) (Function.onFun Disjoint (fun d=>cells d J K)):=by
    intro d _ e _ ne;apply Finset.disjoint_left.mpr;intro u hd he
    have one:=(Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    have two:=(Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_filter.mp he).1).1).1
    exact ne (one.symm.trans two)
  rw [←sum_biUnion pd]
  exact sum_le_sum_of_subset_of_nonneg (fun u hu=>by obtain ⟨d,_,hd⟩:=mem_biUnion.mp hu;exact (mem_filter.mp hd).2)
      (fun u _ _=>nn u)

def cellValue (P Q H:Finset ℕ) (a c:ℕ→ℂ) (d:ℕ) (u:ℕ×ℕ) (b:ℕ):ℂ:=
  ∑h∈H,(μ h:ℂ)*bare (strip P d u.1 h) (strip Q d u.2 h) a c b

theorem mobius_norm (h:ℕ):‖(μ h:ℂ)‖≤1:=by
  rw [Complex.norm_intCast];exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=h))

theorem cell_group_bound {M N L lo hi:ℕ} {S P Q:Finset ℕ} (rows:RowWindow S M) (p:P⊆block N) (q:Q⊆block L)
    (D J K H:Finset ℕ) (dp:0<lo) (ep:0<hi) (dl:∀i∈J,lo ≤ i) (el:∀j∈K,hi≤j) (a c:ℕ→ℂ):
    (∑d∈D,∑b∈S,‖∑u∈cells d J K,cellValue P Q H a c d u b‖)≤
      Real.sqrt (budget M (2*N/lo))*Real.sqrt (budget M (2*L/hi))*
        (Real.sqrt ((K.card:ℝ)*∑n∈P,Wide.τ n^2*‖a n‖^2)*
         Real.sqrt ((J.card:ℝ)*∑n∈Q,Wide.τ n^2*‖c n‖^2)):=by
  classical
  let A:=Real.sqrt (budget M (2*N/lo))*Real.sqrt (budget M (2*L/hi))
  let U (u:ℕ×ℕ) (h:ℕ):ℝ:=Real.sqrt (mass P a h u.1)*Real.sqrt (mass Q c h u.2)
  have up (d:ℕ) (u:ℕ×ℕ) (hu:u∈cells d J K): (∑b∈S,‖cellValue P Q H a c d u b‖)≤A*(∑h∈H,U u h):=by
    obtain ⟨fac,here⟩:=mem_filter.mp hu
    have step (b:ℕ):‖cellValue P Q H a c d u b‖≤∑h∈H,‖bare (strip P d u.1 h) (strip Q d u.2 h) a c b‖:=by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro h _
      rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (mobius_norm _)
    apply (sum_le_sum (fun b (_:b∈S)=>step b)).trans
    rw [sum_comm,mul_sum];apply sum_le_sum;intro h _
    exact piece_cost rows p q dp ep (dl _ (mem_product.mp here).1) (el _ (mem_product.mp here).2) fac a c
  have first (d:ℕ): (∑b∈S,‖∑u∈cells d J K,cellValue P Q H a c d u b‖)≤∑u∈cells d J K,A*(∑h∈H,U u h):=by
    apply (sum_le_sum (fun b (_:b∈S)=>norm_sum_le (cells d J K) (fun u=>cellValue P Q H a c d u b))).trans
    rw [sum_comm];exact sum_le_sum (up d)
  apply (sum_le_sum (fun d (_:d∈D)=>first d)).trans
  apply (cells_sum D J K _ (fun u=>by dsimp [U,A];positivity)).trans
  rw [←mul_sum,sum_comm];simp_rw [sum_product]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [A];positivity)
  exact total_mass H J K P Q a c (fun n hn=>Nat.ne_zero_of_lt (block_mem_exact.mp (p hn)).1)
    (fun n hn=>Nat.ne_zero_of_lt (block_mem_exact.mp (q hn)).1)
end QuadraticLargeSieve.HeathBrownDyadic.Separate
