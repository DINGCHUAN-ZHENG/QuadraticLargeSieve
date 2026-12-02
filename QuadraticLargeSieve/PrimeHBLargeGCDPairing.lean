import QuadraticLargeSieve.PrimeHBLargeGCDEven
import QuadraticLargeSieve.PrimeKernelReciprocity

/-! Exact interchange between the finite coefficient-pair sum in the
wide-sector norm and the complete and small-kernel positive row masses.
This identity applies to composite squarefree column indices as well. -/
noncomputable section
open Finset Function ComplexConjugate
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def scalar (i j:ℕ) (a:ℕ→ℂ):ℝ:=(a i*conj (a j)).re
def tail (M:ℝ) (K i j:ℕ):ℝ:=∑'m:Positive,weight M K m*J i j m.val
def low (M:ℝ) (K i j:ℕ):ℝ:=∑'m:Positive,if core m≤K then positiveTerm i j M m else 0

theorem split_tail {M:ℝ} (pos:0<M) (K i j:ℕ):
    tail M K i j=sourceMass i j M-low M K i j := by
  have hi:=summable_bounded pos K (fun m:Positive=>J_le i j m.val)
  have base:=pos_summable i j pos
  have lo : Summable (fun m:Positive=>if core m≤K then positiveTerm i j M m else 0) :=
    by
      apply (base.indicator (s:={m:Positive|core m≤K})).congr
      intro m
      by_cases h:core m≤K <;> simp [Set.indicator,h]
  apply eq_sub_iff_add_eq.mpr;rw [tail,low,←hi.tsum_add lo];apply tsum_congr;intro m
  by_cases h:K<core m <;> simp [weight,positiveTerm,h,not_le.mpr,le_of_not_gt,mul_comm]

theorem pairFactor (i j:ℕ) (a:ℕ→ℂ) (m:Positive) : pairTerm i j a m=scalar i j a*J i j m.val := by
  simp [pairTerm,scalar,J,symbol,Complex.mul_re,Complex.mul_im];ring

theorem contract {M:ℝ} (pos:0<M) (K:ℕ) (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ):
    pairForm M K S d a=∑i∈S,∑j∈S,if Nat.gcd i j=d then scalar i j a*tail M K i j else 0 := by
  let f (i j:ℕ) (m:Positive) := weight M K m*(if Nat.gcd i j=d then pairTerm i j a m else 0)
  have hs (i j:ℕ) : Summable (f i j) := by
    apply summable_bounded pos K (T:=‖a i‖*‖a j‖);intro m
    split_ifs;exact pair_abs ..;simp;positivity
  unfold pairForm;simp_rw [mul_sum]
  rw [show (∑'m:Positive,∑i∈S,∑j∈S,weight M K m*(if Nat.gcd i j=d then pairTerm i j a m else 0))=
    ∑i∈S,∑'m:Positive,∑j∈S,f i j m from Summable.tsum_finsetSum (fun i _=>summable_sum (fun j _=>hs i j))]
  apply sum_congr rfl;intro i _
  rw [Summable.tsum_finsetSum (fun j _=>hs i j)];apply sum_congr rfl;intro j _
  by_cases eq:Nat.gcd i j=d
  · rw [if_pos eq,tail,←tsum_mul_left];apply tsum_congr;intro m;simp only [f,eq,if_true,pairFactor];ring
  · simp [f,eq]

theorem even_contraction {M:ℝ} (pos:0<M) (K:ℕ) (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ):
    pairForm M K S d a=∑i∈S,∑j∈S,if Nat.gcd i j=d then scalar i j a*(sourceMass i j M-low M K i j) else 0 := by
  simp only [contract pos,split_tail pos]

end QuadraticLargeSieve.HeathBrownDyadic.Wide
