import QuadraticLargeSieve.PrimeHBImprimitive
import QuadraticLargeSieve.PrimeQuarticShell

/-! Absolute truncation of the actual dual Gaussian beyond a squarefree
kernel threshold. Every discarded index is larger than the cutoff, even
if its square cofactor shares a prime with its squarefree part. -/
noncomputable section
open Finset Function Set
namespace QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows

theorem core_le (n:Positive):core n≤n.val:=by
  rw [←kernel_exact n]
  have h:0<multiplier n:=(kernelEquiv.symm n).2.2
  exact Nat.le_mul_of_pos_left _ (pow_pos h 2)

theorem low_source {Q:ℕ} (qp:Q≠0) {M:ℝ} (m:0<M) (K:ℕ):
    ∑b∈smallCores K,row Q M b=∑'n:Positive,if core n≤K then term Q M n else 0:=by
  classical
  let f (n:Positive):=if core n≤K then term Q M n else 0
  have s:Summable f:=by
    apply Summable.of_norm_bounded (summable_pos Q m).norm;intro n;by_cases h:core n≤K <;> simp [f,h]
  have ss:Summable (fun z:SquarefreePositive×Positive=>f (multiply z)):=s.comp_injective kernelEquiv.injective
  change _=∑'n,f n
  rw [quadratic_core_sum f,ss.tsum_prod]
  have point (b:SquarefreePositive):(∑'k:Positive,f (multiply (b,k)))=if b∈smallCores K then row Q M b else 0:=by
    have eq (k:Positive):core (multiply (b,k))=b.val:=(core_mul b.2 k.2).1
    by_cases yes:b.val≤K
    · simp only [f,eq,yes,if_true,mem_small,kernel_row qp m]
    · simp only [f,eq,yes,if_false,mem_small,tsum_zero]
  simp_rw [point]
  rw [tsum_eq_sum (s:=smallCores K) (fun b (hb:b∉smallCores K)=>if_neg hb)]
  exact sum_congr rfl (fun b h=>(if_pos h).symm)

theorem gaussian_power {M:ℝ} (m:0<M) (n:Positive) (j:ℕ):
    G M n.val≤((j+1).factorial:ℝ)*(M/n.val)^(2*(j+1)):=by
  have np:0<(n.val:ℝ):=by exact_mod_cast n.2
  let t:ℝ:=(n.val/M)^2
  have tpos:0<t:=sq_pos_of_pos (div_pos np m)
  have q:(n.val/M)^2≤Real.pi*(n.val/M)^2:=le_mul_of_one_le_left tpos.le (by linarith [Real.two_le_pi])
  have f:0<((j+1).factorial:ℝ):=by positivity
  have e: t^(j+1)≤Real.exp (Real.pi*t)*(j+1).factorial:=
    (pow_le_pow_left₀ tpos.le q (j+1)).trans ((div_le_iff₀ f).mp (Real.pow_div_factorial_le_exp _ (mul_nonneg Real.pi_pos.le tpos.le) (j+1)))
  have eq:(M/n.val)^(2*(j+1))=(t^(j+1))⁻¹:=by
    dsimp [t];rw [pow_mul,←inv_pow,←inv_pow,inv_div]
  rw [eq,G,neg_mul,Real.exp_neg,←div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos tpos _)).mpr
  rw [inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [e]

theorem positive_inv_sq:Summable (fun n:Positive=>((n.val:ℝ)^2)⁻¹):=by
  apply (Real.summable_nat_pow_inv.mpr (by decide:1<2)).comp_injective (Subtype.val_injective)

theorem gaussian_cutoff (j:ℕ):∃C:ℝ,0≤C ∧ ∀{Q K:ℕ},Q≠0→0<K→∀R:ℝ,0<R→
    |mass Q R-∑b∈smallCores K,row Q R b|≤C*R^2*(R/K)^(2*j):=by
  let c:ℝ:=(j+1).factorial
  let Z:=∑'n:Positive,((n.val:ℝ)^2)⁻¹
  have cz:0≤c:=Nat.cast_nonneg _
  have zz:0≤Z:=tsum_nonneg (fun n=>by positivity)
  refine ⟨c*Z,mul_nonneg cz zz,?_⟩
  intro Q K q k R pos
  have kp:0<(K:ℝ):=by exact_mod_cast k
  let F (n:Positive):=if core n≤K then term Q R n else 0
  have fs:Summable F:=by
    apply Summable.of_norm_bounded (summable_pos Q pos).norm;intro n;by_cases h:core n≤K <;> simp [F,h]
  rw [low_source q pos,mass]
  change |(∑'n,term Q R n)-∑'n,F n|≤_
  rw [←(summable_pos Q pos).tsum_sub fs]
  let B:=c*R^2*(R/K)^(2*j)
  have bb:0≤B:=by dsimp [B];positivity
  have bound (n:Positive):‖term Q R n-F n‖≤B*((n.val:ℝ)^2)⁻¹:=by
    by_cases h:core n≤K
    · simp only [F,h,if_true,sub_self,norm_zero];positivity
    · have np:0<(n.val:ℝ):=by exact_mod_cast n.2
      have kn:(K:ℝ)≤n.val:=by exact_mod_cast (le_of_lt (not_le.mp h)).trans (core_le n)
      have dec:R/n.val≤R/K:=div_le_div_of_nonneg_left pos.le kp kn
      simp only [F,h,if_false,sub_zero,term,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<G R n.val from Real.exp_pos _)]
      apply (mul_le_of_le_one_left (Real.exp_pos _).le (Paley.symbol_abs ..)).trans ((gaussian_power pos n j).trans _)
      have power:(R/n.val)^(2*j)≤(R/K)^(2*j):=pow_le_pow_left₀ (by positivity) dec _
      change c*(R/n.val)^(2*(j+1))≤_
      rw [Nat.mul_add,pow_add,Nat.mul_one,div_pow]
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power cz) (show 0≤R^2/(n.val:ℝ)^2 by positivity) using 1 <;> (try dsimp [B]) <;> ring
  have h:=Summable.tsum_le_tsum bound ((summable_pos Q pos).sub fs).norm (positive_inv_sq.mul_left B)
  rw [tsum_mul_left] at h
  apply (norm_tsum_le_tsum_norm ((summable_pos Q pos).sub fs).norm).trans (h.trans_eq ?_)
  dsimp only [B,Z];ring

end QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows
