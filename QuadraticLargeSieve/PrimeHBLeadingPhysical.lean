import QuadraticLargeSieve.PrimeHBLeadingReindex
import QuadraticLargeSieve.PrimeHBPairRemainder
import QuadraticLargeSieve.PrimeHBSieveDensity

/-! Identification of the actual two Gaussian leading terms in the transformed
row with the high signed interval. Both sides use positive (possibly even)
squarefree indices. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading
open PrimitiveRows

theorem short_eq (T Q K:ℕ):
    (∑b∈smallCores K,if b.val.Coprime T then twist Q b.val else 0)=shortSum T Q K := by
  rw [shortSum,←sum_filter,←sum_filter]
  refine sum_bij' (fun (b:SquarefreePositive) _=>b.val)
    (fun b hb=>⟨b,(mem_filter.mp hb).2.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro b hb;obtain ⟨hc,ct⟩:=mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_small.mp hc)),b.2,ct⟩
  · intro b hb;obtain ⟨br,s,c⟩:=mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_small.mpr (Nat.le_of_lt_succ (mem_range.mp br)),c⟩
  · intro _ _;rfl
  · intro _ _;rfl
  · intro _ _;rfl

theorem short_one (Q K:ℕ): (∑b∈smallCores K,twist Q b.val)=shortSum 1 Q K :=by
  simpa using short_eq 1 Q K

theorem leading_val (Q:ℕ) {R:ℝ} (rp:0<R) (b:SquarefreePositive):
    leading Q R b=sieveDensity Q*quartMass*Real.sqrt R*twist Q b.val := by
  rw [leading,twist,Real.sqrt_div (Nat.cast_nonneg _),div_div_eq_mul_div];ring

theorem scale_factor {e Q:ℕ} (ep:0<e) (qp:0<Q) {M:ℝ} (mp:0<M):
    PrimitiveRows.coef Q M e*Real.sqrt (scale Q M e)=Real.sqrt M*((μ e:ℝ)*twist Q e) := by
  have er:0<(e:ℝ):=by exact_mod_cast ep
  have qr:0<(Q:ℝ):=by exact_mod_cast qp
  rw [PrimitiveRows.coef,twist,scale,Real.sqrt_div qr.le,Real.sqrt_div mp.le]
  have em:=Real.sq_sqrt er.le;have mm:=Real.sq_sqrt mp.le
  field_simp [ne_of_gt (Real.sqrt_pos.mpr qr),ne_of_gt (Real.sqrt_pos.mpr er),ne_of_gt (Real.sqrt_pos.mpr mp)]
  rw [em, mm]; ring

theorem primal_val {D Q:ℕ} (dp:0<D) (qp:0<Q) (cp:Q.Coprime D) {M:ℝ} (mp:0<M) (b:SquarefreePositive):
    maskedLeading D Q M b=(sieveDensity Q*quartMass*Real.sqrt M)*((D.totient:ℝ)/D)*
      (if b.val.Coprime D then twist Q b.val else 0) := by
  rw [maskedLeading,sieveDensity_coprime qp dp cp,twist,Real.sqrt_div (Nat.cast_nonneg _),div_div_eq_mul_div]
  split_ifs <;> ring

theorem pair_main {D Q:ℕ} (sf:Squarefree D) (qp:0<Q) (cp:D.Coprime Q) {M:ℝ} (mp:0<M) (K:ℕ):
    pairMain D Q M K=sieveDensity Q*quartMass*Real.sqrt M*
    ∑w∈Ioc K (D^2*K),(gap D K w:ℝ)*twist Q w := by
  let L:=sieveDensity Q*quartMass*Real.sqrt M
  rw [pairMain,←leading_difference sf qp.ne' cp]
  change _-_=L*(_-_)
  rw [mul_sub];congr 1
  · rw [←short_one,kappa,sum_mul,mul_sum]
    apply sum_congr rfl;intro e he
    have ep:=Nat.pos_of_mem_divisors he
    have rp:0<scale Q M e:=div_pos (by exact_mod_cast qp) (div_pos mp (by exact_mod_cast ep))
    simp only [leading_val Q rp,←mul_sum]
    calc _=(sieveDensity Q*quartMass)*(PrimitiveRows.coef Q M e*Real.sqrt (scale Q M e))*
                 ∑b∈smallCores K,twist Q b.val:=by ring
         _=_:=by rw [scale_factor ep qp mp];dsimp [L];ring
  · rw [←short_eq,←mul_assoc,mul_sum]
    apply sum_congr rfl;intro b _;exact primal_val (Nat.pos_of_ne_zero sf.ne_zero) qp cp.symm mp b

end QuadraticLargeSieve.HeathBrownDyadic.Leading
