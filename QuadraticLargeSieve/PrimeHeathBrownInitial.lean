import QuadraticLargeSieve.PrimeHeathBrownInitialFourier
import QuadraticLargeSieve.PrimeHeathBrownIteration
import QuadraticLargeSieve.PrimeAdditiveSieve

/-! The initial exponent in the quadratic large-sieve iteration follows
from the genuine finite Jacobi transform, ordinary additive large sieve
at reduced fractions, and finite operator transposition. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem initial_rows {M N:ℕ} (hm:0<M) (hn:0<N) (a:ℕ→ℂ):
    normSq (block N) (transform (block M) a)≤
      100*((2*(N:ℝ))^2+2*M)*normSq (block M) a:=by
  have t:=AdditiveSieve.farey (2*N) (2*M) (by omega) (by omega) (block N) (block M)
    (fun d hd=>(block_mem_exact.mp hd).2.1) (fun n h=>(block_mem_exact.mp h).2.1) a
  simp only [Nat.cast_mul,Nat.cast_ofNat] at t
  apply LE.le.trans _ t;apply sum_le_sum
  intro d hd;obtain ⟨lo,_,odd,sf⟩:=block_mem_exact.mp hd
  exact row_additive_energy (lt_trans hn lo) sf odd (block M) a

theorem initial_operator {M N:ℕ} (hm:0<M) (hn:0<N):
    B M N ≤ 800*((M:ℝ)+(N:ℝ)^2):=by
  apply B_le M N (by positivity)
  intro a
  have h:=reverse_bound M N (100*((2*(N:ℝ))^2+2*M)) (by positivity) (initial_rows hm hn) a
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _=>sq_nonneg _))
  nlinarith only [Nat.cast_nonneg (α:=ℝ) M]

theorem initial_growth:Growth 2:=by
  intro ε pos
  refine ⟨800,by norm_num,fun M N hm hn=>?_⟩
  have m:(1:ℝ)≤M:=by exact_mod_cast hm
  have n:(1:ℝ)≤N:=by exact_mod_cast hn
  have amp:1≤((M:ℝ)*N)^ε:=Real.one_le_rpow (one_le_mul_of_one_le_of_one_le m n) pos.le
  rw [Real.rpow_two]
  exact (initial_operator hm hn).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) amp) (by positivity))
end QuadraticLargeSieve.HeathBrownDyadic
