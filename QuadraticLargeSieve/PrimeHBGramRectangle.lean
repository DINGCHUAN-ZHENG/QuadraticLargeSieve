import QuadraticLargeSieve.PrimeDyadicSubmatrix
import QuadraticLargeSieve.PrimeHeathBrownAmplification

/-! Absolute Gram sums with two independent coefficient vectors, distinct
column blocks, and row-dependent Jacobi factors, on their genuine dyadic
operator. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

theorem jacobi_right (m i j:ℕ) (hi:i≠0) (hj:j≠0):symbol m (i*j)=symbol m i*symbol m j:=by
  unfold symbol;rw [jacobiSym.mul_right' _ hi hj,Int.cast_mul]

theorem jacobi_norm (m n:ℕ):‖symbol m n‖≤1:=by
  obtain h|h|h:=jacobiSym.trichotomy (m:ℤ) n <;> simp [symbol,h]

theorem transposed_submatrix {M N:ℕ} {S T:Finset ℕ} (rows:S⊆block M) (cols:T⊆block N) (a:ℕ→ℂ):
    normSq S (transpose T a)≤(2*B M N)*normSq T a:=by
  have h:=transposition S T (B N M) (B_nonneg _ _) (submatrix cols rows) a
  exact h.trans (mul_le_mul_of_nonneg_right (B_symmetry ..) (energy_nonneg ..))

def gram (P Q:Finset ℕ) (a c:ℕ→ℂ) (d e m:ℕ):ℂ:=
  ∑i∈P,∑j∈Q,a i*c j*symbol m ((d*i)*(e*j))

theorem gram_eq (P Q:Finset ℕ) (a c:ℕ→ℂ) (d e m:ℕ) (hd:d≠0) (he:e≠0) (pn:∀i∈P,i≠0) (qn:∀j∈Q,j≠0):
    gram P Q a c d e m=(symbol m d*symbol m e)*(transpose P a m*transpose Q c m):=by
  simp only [gram,transpose,sum_mul,mul_sum]
  rw [sum_comm (s:=Q) (t:=P)]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  rw [jacobi_right _ _ _ (mul_ne_zero hd (pn i hi)) (mul_ne_zero he (qn j hj)),
    jacobi_right _ _ _ hd (pn i hi),jacobi_right _ _ _ he (qn j hj)];ring

theorem gram_bound {M N L:ℕ} {S P Q:Finset ℕ} (rows:S⊆block M) (p:P⊆block N) (q:Q⊆block L)
    (a c:ℕ→ℂ) (d e:ℕ) (hd:d≠0) (he:e≠0):
    (∑m∈S,‖gram P Q a c d e m‖)≤
      Real.sqrt (2*B M N*normSq P a)*Real.sqrt (2*B M L*normSq Q c):=by
  calc _ ≤ ∑m∈S,‖transpose P a m‖*‖transpose Q c m‖:=by
         apply sum_le_sum;intro m _;rw [gram_eq _ _ _ _ _ _ _ hd he (fun i hi=>Nat.ne_zero_of_lt ((block_mem_exact.mp (p hi)).1)) (fun j hj=>Nat.ne_zero_of_lt ((block_mem_exact.mp (q hj)).1))];simp only [norm_mul]
         exact mul_le_of_le_one_left (by positivity) (mul_le_one₀ (jacobi_norm ..) (norm_nonneg _) (jacobi_norm ..))
       _≤Real.sqrt (normSq S (transpose P a))*Real.sqrt (normSq S (transpose Q c)):=
         Real.sum_mul_le_sqrt_mul_sqrt .. 
       _≤_:=mul_le_mul (Real.sqrt_le_sqrt (transposed_submatrix rows p a))
         (Real.sqrt_le_sqrt (transposed_submatrix rows q c)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end QuadraticLargeSieve.HeathBrownDyadic.Separate
