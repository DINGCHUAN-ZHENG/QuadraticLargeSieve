import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Finite differences of a genuine two-variable weight in logarithmic
coordinates. Bounds are uniform in the translating row parameter. -/
noncomputable section
open Finset Set
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

structure SmoothWeight (F:ℝ→ℂ) (C:ℝ) where
  slope:ℝ→ℂ
  deriv:∀x,HasDerivAt F (slope x) x
  value:∀x,‖F x‖≤C
  first:∀x,‖slope x‖≤C
  second:∀x y,‖slope x-slope y‖≤C*|x-y|

theorem increment {F D:ℝ→ℂ} {C:ℝ} (der:∀x,HasDerivAt F (D x) x)
    (bound:∀x,‖D x‖≤C) (x y:ℝ):‖F y-F x‖≤C*|y-x|:=by
  simpa [Real.norm_eq_abs] using (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _=>(der z).differentiableAt) (fun z _=>by rw [(der z).deriv];exact bound z) (mem_univ x) (mem_univ y)

theorem mixed {F:ℝ→ℂ} {C:ℝ} (h:SmoothWeight F C) (w x y:ℝ):
    ‖(F (w+x+y)-F (w+x))-(F (w+y)-F w)‖≤C*|x| * |y|:=by
  let q (v:ℝ):=F (v+y)-F v
  have der (v:ℝ):HasDerivAt q (h.slope (v+y)-h.slope v) v:=by
    have add:HasDerivAt (fun u:ℝ=>u+y) 1 v:=(hasDerivAt_id v).add_const y
    have h1 : HasDerivAt (fun u : ℝ => F (u + y)) (h.slope (v + y)) v := by
      simpa only [Function.comp_def, one_smul] using (h.deriv (v + y)).scomp v add
    exact h1.sub (h.deriv v)
  have lim (v:ℝ):‖h.slope (v+y)-h.slope v‖≤C*|y|:=by simpa using h.second (v+y) v
  exact (increment der lim w (w+x)).trans_eq (by simp;ring)

def diff {R:Type*} [Sub R] (f:ℕ→R):ℕ→R
  | 0 => f 0
  | k+1 => f (k+1)-f k

def step (x:ℕ→ℝ):ℕ→ℝ
  | 0 => 1
  | k+1 => |x (k+1)-x k|

theorem step_nonnegative (x:ℕ→ℝ) (k:ℕ):0≤step x k:=by cases k <;> simp [step]

def coeff (F:ℝ→ℂ) (r:ℝ) (x y:ℕ→ℝ) (i j:ℕ):ℂ:=
  diff (fun k=>diff (fun l=>F (r+x k+y l)) j) i

theorem coeff_norm {F:ℝ→ℂ} {C:ℝ} (h:SmoothWeight F C) (r:ℝ) (x y:ℕ→ℝ) (i j:ℕ):
    ‖coeff F r x y i j‖≤C*step x i*step y j:=by
  cases i with
  | zero=>
    cases j with
    | zero=>simpa [coeff,diff,step] using h.value (r+x 0+y 0)
    | succ j=>simpa [coeff,diff,step] using increment h.deriv h.first (r+x 0+y j) (r+x 0+y (j+1))
  | succ i=>
    cases j with
    | zero=>
      have e:=increment h.deriv h.first (r+x i+y 0) (r+x (i+1)+y 0)
      rw [show r+x (i+1)+y 0-(r+x i+y 0)=x (i+1)-x i by ring] at e
      simpa [coeff,diff,step] using e
    | succ j=>
      have e:=mixed h (r+x i+y j) (x (i+1)-x i) (y (j+1)-y j)
      rw [show r+x i+y j+(x (i+1)-x i)=r+x (i+1)+y j by ring,
        show r+x (i+1)+y j+(y (j+1)-y j)=r+x (i+1)+y (j+1) by ring,
        show r+x i+y j+(y (j+1)-y j)=r+x i+y (j+1) by ring] at e
      exact e

theorem telescope {R:Type*} [AddCommGroup R] (f:ℕ→R) (n:ℕ):∑i∈range (n+1),diff f i=f n:=by
  induction n with
  | zero=>simp [diff]
  | succ n ih=>rw [sum_range_succ,ih];simp [diff]

theorem cutoff {R:Type*} [AddCommMonoid R] (f:ℕ→R) {k m:ℕ} (le:k≤m):
    ∑i∈range (m+1),(if i≤k then f i else 0)=∑i∈range (k+1),f i:=by
  rw [←sum_filter];congr 1;ext i;simp;omega

theorem reconstruct (F:ℝ→ℂ) (r:ℝ) (x y:ℕ→ℝ) {i j M N:ℕ} (im:i≤M) (jn:j≤N):
    (∑k∈range (M+1),∑l∈range (N+1), (if (k ≤ i ∧ l ≤ j) then coeff F r x y k l else 0))=F (r+x i+y j):=by
  simp only [ite_and,←ite_sum_zero]
  rw [cutoff _ im]
  simp_rw [cutoff _ jn]
  rw [sum_comm]
  simp only [coeff,telescope]

/-- The logarithms on a positive multiplicative interval have uniformly
bounded total variation for each fixed exponent. -/
theorem variation (u:ℝ) {S:ℕ} (pos:0<S) (m:ℕ):
    (∑k∈range (m+1),step (fun j=>u*Real.log ((S:ℝ)+j)) k)
      =1+|u| * (Real.log ((S:ℝ)+m)-Real.log S):=by
  induction m with
  | zero=>simp [step]
  | succ m ih=>
    rw [sum_range_succ,ih];simp only [step,Nat.cast_succ,←mul_sub,abs_mul]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))]
    ring
end QuadraticLargeSieve.HeathBrownDyadic.Separate
