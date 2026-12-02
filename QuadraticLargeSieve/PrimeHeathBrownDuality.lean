import QuadraticLargeSieve.Arithmetic
import Mathlib.Tactic

/-! Exact dyadic odd-squarefree quadratic-character operators and their
finite-dimensional transposition, including the reciprocity sign at 3 mod 4.
This proves the approximate symmetry in Heath-Brown's Lemma 1. -/
noncomputable section
open Finset Function ComplexConjugate
namespace QuadraticLargeSieve.HeathBrownDyadic

def block (M:ℕ) := (oddSquarefree (2*M)).filter (fun m=>M<m)
def transpose (N:Finset ℕ) (a:ℕ→ℂ) (m:ℕ) := ∑n∈N,a n*symbol m n

private theorem energy_pos (M:Finset ℕ) (a:ℕ→ℂ): 0≤normSq M a:=sum_nonneg (fun _ _=>sq_nonneg _)

theorem transposition (M N:Finset ℕ) (B:ℝ) (nonneg:0≤B)
    (bound:∀u:ℕ→ℂ,normSq N (transform M u)≤B*normSq M u) (a:ℕ→ℂ) :
    normSq M (transpose N a)≤B*normSq N a := by
  let b:=transpose N a
  let v (m:ℕ):=conj (b m)
  have same : normSq M v=normSq M b:=by simp [normSq,v]
  have hnorm : ‖∑n∈N,a n*transform M v n‖=normSq M b:=by
    have hh : (∑n∈N,a n*transform M v n)=∑m∈M,b m*v m:=by
      simp only [transform,mul_sum];rw [sum_comm];apply sum_congr rfl;intro m _
      rw [show b m=∑n∈N,a n*symbol m n from rfl,sum_mul]
      apply sum_congr rfl;intro n _;ring
    rw [hh];simp only [v,Complex.mul_conj',←Complex.ofReal_pow];rw [←Complex.ofReal_sum]
    simp only [Complex.norm_real,Real.norm_eq_abs];exact abs_of_nonneg (energy_pos M b)
  have hcs:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) N (fun n=>‖a n‖) (fun n=>‖transform M v n‖)
  have summ : ‖∑n∈N,a n*transform M v n‖≤∑n∈N,‖a n‖*‖transform M v n‖:=by simpa [norm_mul] using norm_sum_le N (fun n=>a n*transform M v n)
  rw [hnorm] at summ
  have sq:=((sq_le_sq₀ (energy_pos M b) (sum_nonneg (fun _ _=>by positivity))).mpr summ).trans hcs
  change (normSq M b)^2≤normSq N a*normSq N (transform M v) at sq
  have h:=bound v;rw [same] at h
  have hx:=sq.trans (mul_le_mul_of_nonneg_left h (energy_pos N a))
  change normSq M b≤_
  by_cases zero : normSq M b=0
  · rw [zero];exact mul_nonneg nonneg (energy_pos N a)
  · have npos:=lt_of_le_of_ne (energy_pos M b) (Ne.symm zero)
    exact le_of_mul_le_mul_right (a:=normSq M b) (by nlinarith only [hx]) npos

def twist (a:ℕ→ℂ) (n:ℕ) := if n%4=3 then -a n else a n

theorem twist_norm (N:Finset ℕ) (a:ℕ→ℂ):normSq N (twist a)=normSq N a := by
  apply sum_congr rfl;intro n _;by_cases h:n%4=3 <;> simp [twist,h]

theorem reciprocity (M N:Finset ℕ) (mOdd:∀m∈M,Odd m) (nOdd:∀n∈N,Odd n) (a:ℕ→ℂ):
    normSq M (transform N a)≤normSq M (transpose N a)+normSq M (transpose N (twist a)) := by
  unfold normSq;rw [←sum_add_distrib]
  apply sum_le_sum;intro m hm
  have rule (n:ℕ) (hn:n∈N) : symbol n m=(if m%4=3 ∧ n%4=3 then -symbol m n else symbol m n):=by
    have e:=jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (nOdd n hn)) (Nat.odd_iff.mp (mOdd m hm))
    by_cases g:m%4=3 ∧ n%4=3
    · simp only [if_pos g,and_comm (a:=n%4=3) (b:=m%4=3),if_pos g] at *
      unfold symbol;exact_mod_cast e.symm
    · simp only [if_neg g,and_comm (a:=n%4=3) (b:=m%4=3),if_neg g] at *
      unfold symbol;exact_mod_cast e.symm
  by_cases g:m%4=3
  · have eq:transform N a m=transpose N (twist a) m:=by
      apply sum_congr rfl;intro n hn;rw [rule _ hn];by_cases f:n%4=3 <;> simp [g,f,twist]
    rw [eq];exact le_add_of_nonneg_left (sq_nonneg _)
  · have eq:transform N a m=transpose N a m:=by
      apply sum_congr rfl;intro n hn;rw [rule _ hn];simp [g]
    rw [eq];exact le_add_of_nonneg_right (sq_nonneg _)

theorem reverse_bound (M N:ℕ) (B:ℝ) (nonneg:0≤B)
    (bound:∀u:ℕ→ℂ,normSq (block N) (transform (block M) u)≤B*normSq (block M) u) (a:ℕ→ℂ):
    normSq (block M) (transform (block N) a)≤(2*B)*normSq (block N) a := by
  have odd (K n:ℕ) (hn:n∈block K):Odd n:=(mem_filter.mp (mem_filter.mp hn).1).2.1
  have h:=reciprocity (block M) (block N) (odd M) (odd N) a
  have e:=add_le_add (transposition (block M) (block N) B nonneg bound a)
    (transposition (block M) (block N) B nonneg bound (twist a))
  rw [twist_norm] at e;exact (h.trans e).trans_eq (by ring)
end QuadraticLargeSieve.HeathBrownDyadic
