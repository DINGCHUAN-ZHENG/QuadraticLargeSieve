import QuadraticLargeSieve.PrimeHBLargeGCDMobius
import QuadraticLargeSieve.PrimeHBLargeGCDCofactor

/-! Exact Hermitian large-gcd expansion into the signed square norms
of columns divisible by e. There is no absolute value inside a column
transform. -/
noncomputable section
open Finset Function ComplexConjugate
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

private theorem all_pairs (S:Finset ℕ) (a:ℕ→ℂ) (m:Positive) :
    (∑i∈S,∑j∈S,pairTerm i j a m)=‖transpose S a m.val‖^2 := by
  have e : (∑i∈S,∑j∈S,(a i*symbol m.val i)*conj (a j*symbol m.val j)) =
      (transpose S a m.val)*conj (transpose S a m.val) := by
    simp only [transpose,map_sum,sum_mul,mul_sum];rw [sum_comm]
  have r:=congrArg Complex.re e
  simpa only [pairTerm,Complex.re_sum,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re] using r

theorem restricted (S:Finset ℕ) (a:ℕ→ℂ) (m:Positive) (e:ℕ) :
    (∑i∈S,∑j∈S,if e∣i ∧ e∣j then pairTerm i j a m else 0)=‖transpose (multiples S e) a m.val‖^2 := by
  rw [←all_pairs];simp only [multiples,sum_filter]
  apply sum_congr rfl;intro i hi
  by_cases h:e∣i <;> simp [h]

theorem row_expansion {N:ℝ} (nn:0≤N) (D:ℕ) (a:ℕ→ℂ) (m:Positive):
    ‖transpose (columns N) a m.val‖^2 =
      (∑d∈range (D+1),rowPair (columns N) d a m) +
      ∑e∈range (⌊2*N⌋₊+1),(mobiusCut D e:ℝ)*‖transpose (multiples (columns N) e) a m.val‖^2 := by
  let S:=columns N
  let U:=⌊2*N⌋₊
  have small : (∑d∈range (D+1),rowPair S d a m)=
      ∑i∈S,∑j∈S,if Nat.gcd i j≤D then pairTerm i j a m else 0 := by
    unfold rowPair
    rw [sum_comm];apply sum_congr rfl;intro i hi;rw [sum_comm];apply sum_congr rfl;intro j hj
    simp [Nat.lt_succ_iff]
  have big : (∑e∈range (U+1),(mobiusCut D e:ℝ)*‖transpose (multiples S e) a m.val‖^2)=
      ∑i∈S,∑j∈S,if D<Nat.gcd i j then pairTerm i j a m else 0 := by
    simp_rw [←restricted,mul_sum]
    rw [sum_comm];apply sum_congr rfl;intro i hi;rw [sum_comm];apply sum_congr rfl;intro j hj
    have oi:=((mem_columns nn).mp hi)
    have le:i≤U:= Nat.le_floor oi.1.2
    have I:=gcd_weights (j:=j) oi.2.2.ne_zero le D
    have cast:(∑e∈range (U+1),if e∣i ∧ e∣j then (mobiusCut D e:ℝ) else 0)=
      if D<Nat.gcd i j then 1 else 0 := by exact_mod_cast I
    rw [show (if D<Nat.gcd i j then pairTerm i j a m else 0)=(if D<Nat.gcd i j then (1:ℝ) else 0)*pairTerm i j a m by split_ifs <;> simp,←cast,sum_mul]
    apply sum_congr rfl;intro e he;split_ifs <;> simp
  change ‖transpose S a m.val‖^2=_+∑e∈range (U+1),_
  rw [small,big,←all_pairs,←sum_add_distrib]
  apply sum_congr rfl;intro i hi;rw [←sum_add_distrib];apply sum_congr rfl;intro j hj
  by_cases h:Nat.gcd i j≤D <;> simp [h,not_lt.mpr,lt_of_not_ge]

theorem gaussian_expansion {M N:ℝ} (pos:0<M) (nn:0≤N) (K D:ℕ) (a:ℕ→ℂ):
    rowForm M K (columns N) a =
      (∑d∈range (D+1),pairForm M K (columns N) d a) +
      ∑e∈range (⌊2*N⌋₊+1),(mobiusCut D e:ℝ)* rowForm M K (multiples (columns N) e) a := by
  let S:=columns N
  have lo (d:ℕ) := pair_summable pos K S d a
  have hi (e:ℕ) := (row_summable pos K (multiples S e) a).mul_left (mobiusCut D e:ℝ)
  change _=(∑d∈range (D+1),∑'m:Positive,weight M K m*rowPair S d a m) + _
  simp_rw [rowForm,←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun d _=>lo d),←Summable.tsum_finsetSum (fun e _=>hi e),
    ←Summable.tsum_add (summable_sum (fun d _=>lo d)) (summable_sum (fun e _=>hi e))]
  apply tsum_congr;intro m;rw [row_expansion nn D,mul_add,mul_sum,mul_sum]
  congr 1;apply sum_congr rfl;intro e he;ring

end QuadraticLargeSieve.HeathBrownDyadic.Wide
