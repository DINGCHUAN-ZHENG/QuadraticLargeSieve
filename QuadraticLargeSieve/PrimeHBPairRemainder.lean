import QuadraticLargeSieve.PrimeHBPairPoisson
import QuadraticLargeSieve.PrimeQuarticWeighted

/-! Exact separated leading and error terms for the finite square-cofactor
expansions on both sides of Poisson. -/
noncomputable section
open Finset Function Set ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows

def kernelError (Q:ℕ) (r:ℝ):ℝ:=∑h∈Q.divisors,(μ h:ℝ)*(Quartic.rawR (Real.log (r*h))).re

theorem raw_evaluation {r:ℝ} (rp:0<r):
    Quartic.rawR (Real.log r)=((quartSum r-quartMass/r:ℝ):ℂ):=by
  rw [Quartic.rawR,Quartic.logR,Real.exp_log rp,Quartic.remainder,add_sub_cancel_right]
  push_cast;rfl

theorem primitive_euler {Q:ℕ} (qp:Q≠0) {r:ℝ} (rp:0<r):
    primitiveCofactors Q r=sieveDensity Q*quartMass/r+kernelError Q r:=by
  rw [primitive_split qp rp]
  have main:sieveDensity Q*quartMass/r=∑h∈Q.divisors,(μ h:ℝ)*(quartMass/(r*h)):=by
    unfold sieveDensity;rw [sum_mul,sum_div];apply sum_congr rfl;intro d _;ring
  rw [main,kernelError,←sum_add_distrib]
  apply sum_congr rfl;intro h hh
  have hr:0<r*h:=mul_pos rp (by exact_mod_cast Nat.pos_of_mem_divisors hh)
  rw [raw_evaluation hr,Complex.ofReal_re];ring

def leading (Q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  ch Q b.val*(sieveDensity Q*quartMass/Real.sqrt (b.val/M))
def error (Q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  ch Q b.val*kernelError Q (Real.sqrt (b.val/M))
def maskedLeading (d Q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  if b.val.Coprime d then ch Q b.val*(sieveDensity (Q*d)*quartMass/Real.sqrt (b.val/M)) else 0
def maskedError (d Q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  if b.val.Coprime d then ch Q b.val*kernelError (Q*d) (Real.sqrt (b.val/M)) else 0

theorem row_split {Q:ℕ} (qp:Q≠0) {M:ℝ} (mp:0<M) (b:SquarefreePositive):
    row Q M b=leading Q M b+error Q M b:=by
  have r:0<Real.sqrt (b.val/M):=Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.pos_of_ne_zero b.2.ne_zero) mp)
  rw [row,primitive_euler qp r,leading,error,mul_add]

theorem masked_row_split {d Q:ℕ} (dp:d≠0) (qp:Q≠0) {M:ℝ} (mp:0<M) (b:SquarefreePositive):
    maskedRow d Q M b=maskedLeading d Q M b+maskedError d Q M b:=by
  have r:0<Real.sqrt (b.val/M):=Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.pos_of_ne_zero b.2.ne_zero) mp)
  unfold maskedRow maskedLeading maskedError
  split_ifs <;> simp only [primitive_euler (mul_ne_zero qp dp) r,mul_add,add_zero]

def coef (Q:ℕ) (M:ℝ) (e:ℕ):ℝ:=(μ e:ℝ)*ch Q e*(M/e/Real.sqrt Q)
def scale (Q:ℕ) (M:ℝ) (e:ℕ):ℝ:=(Q:ℝ)/(M/e)
def discarded (d Q:ℕ) (M:ℝ) (K:ℕ):ℝ:=
  ∑e∈d.divisors,coef Q M e*(mass Q (scale Q M e)-∑b∈smallCores K,row Q (scale Q M e) b)
def pairMain (d Q:ℕ) (M:ℝ) (K:ℕ):ℝ:=
  (∑e∈d.divisors,coef Q M e*∑b∈smallCores K,leading Q (scale Q M e) b)-
    ∑b∈smallCores K,maskedLeading d Q M b
def dualError (d Q:ℕ) (M:ℝ) (K:ℕ):ℝ:=
  ∑e∈d.divisors,coef Q M e*∑b∈smallCores K,error Q (scale Q M e) b
def directError (d Q:ℕ) (M:ℝ) (K:ℕ):ℝ:=∑b∈smallCores K,maskedError d Q M b

theorem pair_decomposition {d i j:ℕ} (dp:d≠0) (ip:i≠0) (jp:j≠0) (ql:1 < i*j)
    (sf:Squarefree (i*j)) (hq:(i*j)%4=1) {M:ℝ} (mp:0<M) (K:ℕ):
    Wide.tail M K (d*i) (d*j)=pairMain d (i*j) M K+dualError d (i*j) M K-
      directError d (i*j) M K+discarded d (i*j) M K:=by
  let Q:=i*j
  have qn:Q≠0:=sf.ne_zero
  have qp:0<(Q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have pos (e:ℕ) (he:e∈d.divisors):0<scale Q M e:=div_pos qp (div_pos mp (by exact_mod_cast Nat.pos_of_mem_divisors he))
  rw [actual_transformed_tail dp ip jp ql sf hq mp]
  change (∑e∈d.divisors,coef Q M e*∑'b,row Q (scale Q M e) b)-_ = _
  have sums:(∑e∈d.divisors,coef Q M e*∑'b,row Q (scale Q M e) b)=
      (∑e∈d.divisors,coef Q M e*∑b∈smallCores K,leading Q (scale Q M e) b)+dualError d Q M K+discarded d Q M K:=by
    unfold discarded dualError;rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro e he
    rw [←mass_rows qn (pos e he)]
    simp only [row_split qn (pos e he),sum_add_distrib];ring
  rw [sums]
  change _-(∑b∈smallCores K,maskedRow d Q M b)=pairMain d Q M K+dualError d Q M K-directError d Q M K+discarded d Q M K
  simp only [masked_row_split dp qn mp,sum_add_distrib,pairMain,directError];ring

end QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows
