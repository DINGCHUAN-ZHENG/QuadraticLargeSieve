import QuadraticLargeSieve.PrimeHBGramCutoff

/-! The contracted column envelope obeys the actual reciprocal growth
bound with only the logarithmic bin count as an additional loss. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

theorem block_card (M:ℕ):(block M).card≤M:=by
  have sub:block M⊆Ioc M (2*M):=fun _ h=>mem_Ioc.mpr ⟨(block_mem_exact.mp h).1,(block_mem_exact.mp h).2.1⟩
  simpa only [Nat.card_Ioc,show 2*M-M=M by omega] using card_le_card sub

theorem budget_growth {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε):
    ∃A:ℝ,0<A ∧ ∀M X:ℕ,0<M→0<X→budget M X≤A*((M:ℝ)*X)^ε*((M:ℝ)^ξ+X):=by
  let δ:=ε/2
  have dp:0<δ:=by dsimp [δ];positivity
  obtain ⟨C,pc,each⟩:=grow δ dp
  obtain ⟨D,pd,bins⟩:=count_bound δ dp
  let K:=max 1 C
  have kp:0<K:=zero_lt_one.trans_le (le_max_left ..)
  refine ⟨D*K,mul_pos pd kp,?_⟩;intro M X mp xp'
  have m:1≤(M:ℝ):=by exact_mod_cast mp
  have x:1≤(X:ℝ):=by exact_mod_cast xp'
  have mx:1≤(M:ℝ)*X:=one_le_mul_of_one_le_of_one_le m x
  have amp:1≤((M:ℝ)*X)^δ:=Real.one_le_rpow mx dp.le
  let R:=K*((M:ℝ)*X)^δ*((M:ℝ)^ξ+X)
  have t:1≤K*((M:ℝ)*X)^δ:=one_le_mul_of_one_le_of_one_le (le_max_left ..) amp
  have trivial:(M:ℝ)≤R:=by
    have base:(M:ℝ)≤(M:ℝ)^ξ:=by simpa using Real.rpow_le_rpow_of_exponent_le m xp
    exact (base.trans (le_add_of_nonneg_right (Nat.cast_nonneg X))).trans
      (le_mul_of_one_le_left (by positivity) t)
  have en:envelope M X≤R:=by
    apply max_le ((by exact_mod_cast block_card M : ((block M).card:ℝ)≤M).trans trivial)
    apply max_le ((le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg M) ξ)).trans (le_mul_of_one_le_left (by positivity) t))
    apply Finset.sup'_le;intro k hk
    by_cases k0:k=0
    · subst k
      have empty:block 0=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (block_card 0))
      have z:=B_naive 0 M
      simp only [empty,card_empty,Nat.cast_zero,zero_mul] at z
      exact z.trans ((Nat.cast_nonneg M).trans trivial)
    · have le:k≤X:=Nat.le_of_lt_succ (mem_range.mp hk)
      apply (each k M (Nat.pos_of_ne_zero k0) mp).trans
      have sc:((k:ℝ)*M)^δ≤((M:ℝ)*X)^δ:=Real.rpow_le_rpow (by positivity)
        (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (Nat.cast_nonneg M)) dp.le
      exact mul_le_mul (mul_le_mul (le_max_right ..) sc (by positivity) kp.le)
        (by rw [add_comm];gcongr) (by positivity) (by positivity)
  have xamp:(X:ℝ)^δ≤((M:ℝ)*X)^δ:=Real.rpow_le_rpow (Nat.cast_nonneg _) (le_mul_of_one_le_left (Nat.cast_nonneg _) m) dp.le
  have f: ((M:ℝ)*X)^δ*((M:ℝ)*X)^δ=((M:ℝ)*X)^ε:=by
    rw [←Real.rpow_add (by positivity:(0:ℝ)<M*X)];congr 1;dsimp [δ];ring
  apply (mul_le_mul ((bins X xp').trans (mul_le_mul_of_nonneg_left xamp pd.le)) en (envelope_nonnegative ..) (by positivity)).trans_eq
  dsimp [R];rw [←f];ring

end QuadraticLargeSieve.HeathBrownDyadic.Separate
