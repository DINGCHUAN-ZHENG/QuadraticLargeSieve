import QuadraticLargeSieve.PrimeHBLeadingFactors
import QuadraticLargeSieve.PrimeHBLeadingSquare

/-! Finite reindexing of the genuine kappa/totient terms by the positive
row index w=e*b or w=e^2*b, respectively. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading

def shortSum (T Q K:ℕ):ℝ:=∑b∈range (K+1),if Squarefree b ∧ b.Coprime T then twist Q b else 0

theorem reindex {n:ℕ} (np:0<n) (T K U:ℕ) (lim:n*K≤U) (f:ℕ→ℝ):
    (∑w∈range (U+1), if n∣w ∧ w/n≤K ∧ Squarefree (w/n) ∧ (w/n).Coprime T then f w else 0)=
    ∑b∈range (K+1),if Squarefree b ∧ b.Coprime T then f (n*b) else 0 := by
  rw [←sum_filter,←sum_filter]
  refine sum_nbij' (·/n) (n*·) ?_ ?_ ?_ ?_ ?_
  · intro w hw;obtain ⟨_,_,b,s,c⟩:=mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b),s,c⟩
  · intro b hb;obtain ⟨bk,s,c⟩:=mem_filter.mp hb
    have bl:b≤K:=by have:=mem_range.mp bk;omega
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left n bl).trans lim)),dvd_mul_right ..,?_⟩
    simpa [Nat.mul_div_cancel_left _ np] using And.intro bl (And.intro s c)
  · intro w hw;exact Nat.mul_div_cancel' (mem_filter.mp hw).2.1
  · intro b _;exact Nat.mul_div_cancel_left _ np
  · intro w hw;rw [Nat.mul_div_cancel' (mem_filter.mp hw).2.1]

theorem convolution (k D T Q K U:ℕ) (lim:D^k*K≤U):
    (∑w∈range (U+1),(coef k D T K w:ℝ)*twist Q w)=
    (∑e∈D.divisors,(μ e:ℝ)*twist Q (e^k))*shortSum T Q K := by
  classical
  simp only [coef,Int.cast_sum,sum_mul]
  rw [sum_comm];apply sum_congr rfl;intro e he
  have ep:=Nat.pos_of_mem_divisors he
  have bd:e≤D:=Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.dvd_of_mem_divisors he)
  suffices (∑w∈range (U+1),if e^k∣w ∧ w/e^k≤K ∧ Squarefree (w/e^k) ∧ (w/e^k).Coprime T
      then (μ e:ℝ)*twist Q w else 0)=(μ e:ℝ)*twist Q (e^k)*shortSum T Q K by
    convert this using 1;apply sum_congr rfl;intro w _;split_ifs <;> simp
  rw [reindex (pow_pos ep _) _ _ _ ((Nat.mul_le_mul_right K (Nat.pow_le_pow_left bd k)).trans lim),shortSum,mul_sum]
  apply sum_congr rfl;intro b _;split_ifs <;> simp [twist_mul,mul_assoc]

theorem leading_difference {D Q:ℕ} (sf:Squarefree D) (qp:Q≠0) (cp:D.Coprime Q) (K:ℕ):
    kappa D Q*shortSum 1 Q K-(D.totient:ℝ)/D*shortSum D Q K=
    ∑w∈Ioc K (D^2*K),(gap D K w:ℝ)*twist Q w := by
  let U:=D^2*K
  have du:D^1*K≤U:=by simpa [U] using Nat.mul_le_mul_right K (Nat.le_self_pow (by decide:2≠0) D)
  have a:=convolution 1 D 1 Q K U du
  simp only [pow_one] at a
  have b:=convolution 2 D D Q K U le_rfl
  rw [factor_square sf qp cp] at b
  rw [kappa,←a,←b,←sum_sub_distrib]
  calc _=∑w∈range (U+1),(gap D K w:ℝ)*twist Q w:=by
          apply sum_congr rfl;intro w _;simp [gap,sub_mul]
       _=_:=by
          symm;apply sum_subset_zero_on_sdiff
          · intro w hw;exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hw).2)
          · intro w hw
            obtain ⟨bu,no⟩:=mem_sdiff.mp hw
            have uw:w≤U:=by have:=mem_range.mp bu;omega
            have le:w≤K:=le_of_not_gt (fun h=>no (mem_Ioc.mpr ⟨h,uw⟩))
            simp [cancel_below sf le]
          · intro _ _;rfl

end QuadraticLargeSieve.HeathBrownDyadic.Leading
