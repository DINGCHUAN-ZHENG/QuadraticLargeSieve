import QuadraticLargeSieve.PrimeHBWeightedDivisor
import QuadraticLargeSieve.PrimeHBGramCost

/-! Concrete windows used by the two Gaussian error terms. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate
structure Windows where
  M:ℕ
  N:ℕ
  L:ℕ
  lo:ℕ
  hi:ℕ
  rows:Finset ℕ
  left:Finset ℕ
  right:Finset ℕ
  divisors:Finset ℕ
  fst:Finset ℕ
  snd:Finset ℕ
  rows_in:RowWindow rows M
  left_in:left⊆block N
  right_in:right⊆block L
  row_pos:0<M
  left_pos:0<N
  right_pos:0<L
  divisor_pos:∀d∈divisors,d≠0
  lo_pos:0<lo
  hi_pos:0<hi
  fst_low:∀i∈fst,lo ≤ i
  snd_low:∀j∈snd,hi ≤ j

namespace Windows
variable (W:Windows)
def cost:=gramCost W.M W.N W.L W.lo W.hi W.fst W.snd W.left W.right
def row:=weightedRow W.left W.right W.fst W.snd
def total (a c:ℕ→ℂ) (F:ℝ→ℂ) (r:ℕ→ℕ→ℝ) (u v:ℝ):ℝ:=
  ∑d∈W.divisors,∑b∈W.rows,‖W.row a c d b F (r d b) u v‖

theorem bound (a c:ℕ→ℂ) {F:ℝ→ℂ} {C:ℝ} (f:SmoothWeight F C) (r:ℕ→ℕ→ℝ) (u v:ℝ):
    W.total a c F r u v≤C*(1+|u| * Real.log 2)*(1+|v| * Real.log 2)*W.cost a c:=
  weighted_divisor_bound W.rows_in W.left_in W.right_in W.left_pos W.right_pos _ _ _ W.divisor_pos
    W.lo_pos W.hi_pos W.fst_low W.snd_low a c f r u v

theorem nonnegative (a c:ℕ→ℂ):0≤W.cost a c:=by unfold cost gramCost;positivity

private theorem one_side (S T:Finset ℕ) (a p:ℕ→ℂ) {k:ℝ} (nn:0≤k) (le:∀n∈T,‖p n‖≤k*‖a n‖):
    Real.sqrt ((S.card:ℝ)*tauEnergy T p)≤k*Real.sqrt ((S.card:ℝ)*tauEnergy T a):=by
  have e:tauEnergy T p≤k^2*tauEnergy T a:=by
    simp only [tauEnergy,mul_sum];apply sum_le_sum;intro n hn
    have q:‖p n‖^2≤(k*‖a n‖)^2:=(sq_le_sq₀ (norm_nonneg _) (mul_nonneg nn (norm_nonneg _))).mpr (le n hn)
    apply (mul_le_mul_of_nonneg_left q (sq_nonneg (Wide.τ n))).trans_eq;ring
  have est:=mul_le_mul_of_nonneg_left e (Nat.cast_nonneg S.card)
  rw [show (S.card:ℝ)*(k^2*tauEnergy T a)=k^2*(S.card*tauEnergy T a) by ring] at est
  simpa only [Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq nn] using Real.sqrt_le_sqrt est

theorem cost_scaled (a c p q:ℕ→ℂ) {k t:ℝ} (kn:0≤k) (tn:0≤t)
    (le:∀n∈W.left,‖p n‖≤k*‖a n‖) (re:∀n∈W.right,‖q n‖≤t*‖c n‖):
    W.cost p q≤k*t*W.cost a c:=by
  unfold cost gramCost
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (one_side _ _ _ _ kn le) (one_side _ _ _ _ tn re)
    (Real.sqrt_nonneg _) (mul_nonneg kn (Real.sqrt_nonneg _))) (by positivity)).trans_eq
  ring

def active (d:ℕ):Prop:=∃n∈W.left,∃m∈W.right,admissible d W.fst W.snd n m
theorem active_low {d:ℕ} (a:W.active d):W.lo*W.hi≤d:=by
  obtain ⟨n,_,m,_,cop,dvd,first,second⟩:=a
  have eq:=(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr dvd
  exact (Nat.mul_le_mul (W.fst_low _ first) (W.snd_low _ second)).trans_eq eq

theorem inactive {d:ℕ} (a:¬W.active d) (b:ℕ) (p q:ℕ→ℂ) (F:ℝ→ℂ) (r u v:ℝ):
    W.row p q d b F r u v=0:=by
  apply sum_eq_zero;intro n hn;apply sum_eq_zero;intro m hm
  exact if_neg (fun h=>a ⟨n,hn,m,hm,h⟩)

theorem scale_rows (a c p q:ℕ→ℂ) (F G:ℝ→ℂ) (r:ℕ→ℕ→ℝ) (u v:ℝ) (w:ℕ→ℕ→ℂ) {E:ℝ}
    (nn:0≤E) (small:∀d∈W.divisors,∀b∈W.rows,W.active d→‖w d b‖≤E)
    (eq:∀d∈W.divisors,∀b∈W.rows,W.row a c d b F (r d b) u v=w d b*W.row p q d b G (r d b) u v):
    W.total a c F r u v≤E*W.total p q G r u v:=by
  unfold total;rw [mul_sum];apply sum_le_sum;intro d hd;rw [mul_sum];apply sum_le_sum;intro b hb
  by_cases active:W.active d
  · rw [eq d hd b hb,norm_mul];exact mul_le_mul_of_nonneg_right (small d hd b hb active) (norm_nonneg _)
  · rw [W.inactive active b a c F, norm_zero];exact mul_nonneg nn (norm_nonneg _)
end Windows
end QuadraticLargeSieve.HeathBrownDyadic.Separate
