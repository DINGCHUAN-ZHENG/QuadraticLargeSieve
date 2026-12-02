import QuadraticLargeSieve.PrimeHBWindowPartition

/-! A modulus sum with its actual coprime product divisors is bounded
by the finite sum of complete squarefree-row and divisor windows. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition

def Data.signedKernel (s:Data) (a c:ℕ→ℂ) (F:ℝ→ℂ) (r:ℕ→ℕ→ℝ) (u v:ℝ):ℂ:=
  ∑n∈s.P,∑m∈s.Q,if n.Coprime m then
    ∑d∈(n*m).divisors,∑b∈s.S,(μ d:ℂ)*
      (a n*c m*symbol b (n*m)*F (r d b+u*Real.log n+v*Real.log m)) else 0

theorem Data.collect_divisors (s:Data) (cover:∀n∈s.P,∀m∈s.Q,(n*m).divisors⊆s.D)
    (a c:ℕ→ℂ) (F:ℝ→ℂ) (r:ℕ→ℕ→ℝ) (u v:ℝ):
    s.signedKernel a c F r u v=∑d∈s.D,∑b∈s.S,(μ d:ℂ)*s.raw a c d b F (r d b) u v:=by
  unfold Data.signedKernel Data.raw
  simp_rw [mul_sum]
  rw [transpose_four s.D s.S s.P s.Q]
  apply sum_congr rfl;intro n hn
  apply sum_congr rfl;intro m hm
  have np:=s.np.trans (block_mem_exact.mp (s.left hn)).1
  have mp:=s.lp.trans (block_mem_exact.mp (s.right hm)).1
  have ne:(n*m)≠0:=mul_ne_zero np.ne' mp.ne'
  by_cases cp:n.Coprime m
  · rw [if_pos cp]
    simp only [mul_ite,mul_zero]
    rw [←Finset.sum_subset (cover n hn m hm) (fun d _ dh=>by
        have z:¬d∣n*m:=fun h=>dh (Nat.mem_divisors.mpr ⟨h,ne⟩)
        simp [z])]
    apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro b _;rw [if_pos ⟨cp,(Nat.mem_divisors.mp hd).1⟩]
  · rw [if_neg cp];simp [ite_and,if_neg cp]

theorem Data.full_shell_bound (s:Data) (cover:∀n∈s.P,∀m∈s.Q,(n*m).divisors⊆s.D)
    (a c:ℕ→ℂ) (F:ℝ→ℂ) (r:ℕ→ℕ→ℝ) (u v:ℝ):
    ‖s.signedKernel a c F r u v‖ ≤
      ∑i∈range (count s.B),∑j∈range (count (2*s.N)),∑k∈range (count (2*s.L)),
        (s.window i j k).total a c F r u v:=by
  classical
  let J:=range (count (2*s.N))
  let K:=range (count (2*s.L))
  let I:=range (count s.B)
  let Z (d b:ℕ):ℝ:=‖s.raw a c d b F (r d b) u v‖
  have zeroth:‖s.signedKernel a c F r u v‖≤∑d∈s.D,∑b∈s.S,Z d b:=by
    rw [s.collect_divisors cover]
    apply (norm_sum_le ..).trans;apply sum_le_sum;intro d _
    apply (norm_sum_le ..).trans;apply sum_le_sum;intro b _
    rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (mobius_norm d)
  have regroup:(∑d∈s.D,∑b∈s.S,Z d b)=∑i∈I,∑d∈s.D,∑b∈rowBin s.S i,Z d b:=by
    rw [sum_comm (s:=I) (t:=s.D)]
    apply sum_congr rfl;intro d _
    exact (sum_fiberwise_of_maps_to (fun b hb=>valid_bin (s.rows hb)) (Z d)).symm
  apply (zeroth.trans_eq regroup).trans;apply sum_le_sum;intro i _
  change (∑d∈s.D,∑b∈rowBin s.S i,Z d b)≤∑j∈J,∑k∈K,
    ∑d∈s.D,∑b∈rowBin s.S i,‖(s.window i j k).row a c d b F (r d b) u v‖
  rw [transpose_four J K s.D (rowBin s.S i)]
  apply sum_le_sum;intro d _;apply sum_le_sum;intro b _
  change ‖s.raw a c d b F (r d b) u v‖≤_
  rw [s.split_row a c d b i]
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro j _
  exact norm_sum_le ..

/-- The finite divisor interval required for the full sum never omits a
divisor, including 1 or the whole product. -/
theorem covers_products {P Q:Finset ℕ} {N L:ℕ} (left:P⊆block N) (right:Q⊆block L)
    {n m:ℕ} (hn:n∈P) (hm:m∈Q):(n*m).divisors⊆Icc 1 ((2*N)*(2*L)):=by
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans
    (Nat.mul_le_mul (block_mem_exact.mp (left hn)).2.1 (block_mem_exact.mp (right hm)).2.1)⟩

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition
