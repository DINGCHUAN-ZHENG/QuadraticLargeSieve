import QuadraticLargeSieve.PrimeHBGaussianTail
import QuadraticLargeSieve.PrimeHBLargeGCDPairing

/-! Exact full- and low-row comparison for the original two column indices,
including the contribution from square factors sharing ramified primes. -/
noncomputable section
open Finset Function Set ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows

theorem from_columns {d i j:ℕ} (dp:d≠0) (ip:i≠0) (jp:j≠0) (M:ℝ) (n:Positive):
    positiveTerm (d*i) (d*j) M n=masked d (i*j) M n:=by
  change (ch (d*i) n.val*ch (d*j) n.val)*G M n.val=_
  rw [ramified dp ip jp]
  by_cases h:n.val.Coprime d <;> simp [masked,term,h]

theorem full_from_columns {d i j:ℕ} (dp:d≠0) (ip:i≠0) (jp:j≠0) (M:ℝ):
    sourceMass (d*i) (d*j) M=∑'n:Positive,masked d (i*j) M n:=tsum_congr (from_columns dp ip jp M)

def maskedRow (d Q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  if b.val.Coprime d then ch Q b.val*primitiveCofactors (Q*d) (Real.sqrt (b.val/M)) else 0

theorem masked_kernel {d Q:ℕ} (qp:Q≠0) {M:ℝ} (m:0<M) (b:SquarefreePositive):
    (∑'k:Positive,masked d Q M (multiply (b,k)))=maskedRow d Q M b:=by
  have bp:0<(b.val:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero b.2.ne_zero
  let r:=Real.sqrt (b.val/M)
  have rp:0<r:=Real.sqrt_pos.mpr (div_pos bp m)
  have sq:r^2=b.val/M:=Real.sq_sqrt (div_pos bp m).le
  have point (k:Positive):masked d Q M (multiply (b,k))=
      if b.val.Coprime d then ch Q b.val*(if k.val.Coprime (Q*d) then quart r k.val else 0) else 0:=by
    have eq:G M (multiply (b,k)).val=quart r k.val:=by
      unfold G quart;congr 1;change -Real.pi*((((k.val^2*b.val:ℕ):ℝ))/M)^2=_
      push_cast;rw [mul_pow,show r^4=(r^2)^2 by ring,sq];ring
    have cd:(multiply (b,k)).val.Coprime d ↔ k.val.Coprime d ∧ b.val.Coprime d:=by
      rw [show (multiply (b,k)).val=k.val^2*b.val by rfl,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide:0<2)]
    simp only [masked,cd,term,eq];change (if _ then ch Q ((k.val^2*b.val:ℕ):ℤ)*_ else 0)=_
    simp only [square_cofactor qp,Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all <;> tauto
  by_cases g:b.val.Coprime d
  · simp_rw [point,if_pos g];rw [tsum_mul_left,maskedRow,if_pos g,sample_coprime _ rp]
  · simp only [point,g,if_false,tsum_zero,maskedRow]

theorem low_from_columns {d i j:ℕ} (dp:d≠0) (ip:i≠0) (jp:j≠0) {M:ℝ} (m:0<M) (K:ℕ):
    Wide.low M K (d*i) (d*j)=∑b∈smallCores K,maskedRow d (i*j) M b:=by
  classical
  let f (n:Positive):=if core n≤K then masked d (i*j) M n else 0
  have fs:Summable f:=by
    apply Summable.of_norm_bounded (summable_pos (i*j) m).norm
    intro n;by_cases h:core n≤K
    · change ‖if _ then _ else _‖≤_;rw [if_pos h,masked];split <;> simp
    · change ‖if _ then _ else _‖≤_;rw [if_neg h,norm_zero];exact norm_nonneg _
  have s:Summable (fun z:SquarefreePositive×Positive=>f (multiply z)):=fs.comp_injective kernelEquiv.injective
  unfold Wide.low;simp only [from_columns dp ip jp]
  change (∑'n,f n)=_
  rw [quadratic_core_sum f,s.tsum_prod]
  have point (b:SquarefreePositive):(∑'k:Positive,f (multiply (b,k)))=if b∈smallCores K then maskedRow d (i*j) M b else 0:=by
    have eq (k:Positive):core (multiply (b,k))=b.val:=(core_mul b.2 k.2).1
    by_cases h:b.val≤K <;> simp only [f,eq,h,if_true,if_false,mem_small,tsum_zero,masked_kernel (mul_ne_zero ip jp) m]
  simp_rw [point];rw [tsum_eq_sum (s:=smallCores K) (fun b (hb:b∉smallCores K)=>if_neg hb)]
  exact sum_congr rfl (fun b hb=>if_pos hb)

theorem actual_transformed_tail {d i j:ℕ} (dp:d≠0) (ip:i≠0) (jp:j≠0) (ql:1 < i*j)
    (sf:Squarefree (i*j)) (hq:(i*j)%4=1) {M:ℝ} (m:0<M) (K:ℕ):
    Wide.tail M K (d*i) (d*j)=
      (∑e∈d.divisors,(μ e:ℝ)*ch (i*j) e*(M/e/Real.sqrt (i*j:ℕ))*
        (∑'b:SquarefreePositive,row (i*j) ((i*j:ℕ)/(M/e)) b))-
      ∑b∈smallCores K,maskedRow d (i*j) M b:=by
  rw [Wide.split_tail m,full_from_columns dp ip jp,low_from_columns dp ip jp m,masked_poisson dp ql sf hq m]

end QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows
