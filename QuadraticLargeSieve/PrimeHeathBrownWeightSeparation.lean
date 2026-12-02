import QuadraticLargeSieve.PrimeHeathBrownWeightDifferences

/-! Removing a coupled two-variable weight from the sum over absolute
values of rows retains all pair restrictions in the kernel. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate
variable {β ι:Type*}
def cutSum (T:Finset ι) (n m:ι→ℕ) (K:β→ι→ℂ) (b:β) (i j:ℕ):ℂ:=
  ∑t∈T, (if (i ≤ n t ∧ j ≤ m t) then K b t else 0)

theorem partial_expand (T:Finset ι) (n m:ι→ℕ) (K:β→ι→ℂ) (b:β)
    (F:ℝ→ℂ) (r:ℝ) (x y:ℕ→ℝ) {M N:ℕ} (nm:∀t∈T,n t≤M) (mm:∀t∈T,m t≤N):
    (∑t∈T,K b t*F (r+x (n t)+y (m t)))=
    ∑i∈range (M+1),∑j∈range (N+1),coeff F r x y i j*cutSum T n m K b i j:=by
  classical
  unfold cutSum;simp only [mul_sum]
  simp_rw [sum_comm (s:=range (N+1)) (t:=T)]
  rw [sum_comm (s:=range (M+1)) (t:=T)]
  apply sum_congr rfl;intro t ht
  rw [←reconstruct F r x y (nm t ht) (mm t ht),mul_sum]
  apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _
  split_ifs <;> simp_all [mul_comm]

/-- Two-dimensional summation by parts with all sample thresholds common
to every row and with no restriction on the row's logarithmic scale. -/
theorem weighted_rows (S:Finset β) (T:Finset ι) (n m:ι→ℕ) (K:β→ι→ℂ) (r:β→ℝ)
    {F:ℝ→ℂ} {C:ℝ} (h:SmoothWeight F C) (x y:ℕ→ℝ) {M N:ℕ}
    (nm:∀t∈T,n t≤M) (mm:∀t∈T,m t≤N) {Q:ℝ}
    (box:∀i≤M,∀j≤N,(∑b∈S,‖cutSum T n m K b i j‖)≤Q):
    (∑b∈S,‖∑t∈T,K b t*F (r b+x (n t)+y (m t))‖)≤
      C*(∑i∈range (M+1),step x i)*(∑j∈range (N+1),step y j)*Q:=by
  classical
  let U:=range (M+1)
  let V:=range (N+1)
  let R (b:β)(i j:ℕ):=C*step x i*step y j*‖cutSum T n m K b i j‖
  have point (b:β):‖∑t∈T,K b t*F (r b+x (n t)+y (m t))‖≤∑i∈U,∑j∈V,R b i j:=by
    rw [partial_expand T n m K b F (r b) x y nm mm]
    apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _
    apply (norm_sum_le ..).trans;apply sum_le_sum;intro j _
    rw [norm_mul];exact mul_le_mul_of_nonneg_right (coeff_norm h _ _ _ _ _) (norm_nonneg _)
  apply (sum_le_sum (fun b (_:b∈S)=>point b)).trans
  rw [sum_comm];simp_rw [sum_comm (s:=S) (t:=V)]
  calc _ ≤ ∑i∈U,∑j∈V,C*step x i*step y j*Q:=by
         apply sum_le_sum;intro i hi;apply sum_le_sum;intro j hj
         dsimp only [R];rw [←mul_sum]
         have cc:0≤C:=(norm_nonneg _).trans (h.value 0)
         exact mul_le_mul_of_nonneg_left (box i (Nat.le_of_lt_succ (mem_range.mp hi))
           j (Nat.le_of_lt_succ (mem_range.mp hj))) (mul_nonneg (mul_nonneg cc (step_nonnegative ..)) (step_nonnegative ..))
       _=_:=by dsimp [U,V];simp only [←sum_mul,←mul_sum]

end QuadraticLargeSieve.HeathBrownDyadic.Separate
