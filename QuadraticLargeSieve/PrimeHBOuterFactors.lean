import QuadraticLargeSieve.PrimeHBPhysicalWindows
import QuadraticLargeSieve.PrimeHBGaussianGram

/-! The signed outer ramified-divisor sums, including the two parity
pieces, and the four pairs of actual cofactor windows. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical

theorem divisor_pair_norm (d:ℕ) (w p q:ℕ→ℂ) (t:ℕ→ℝ) {R:ℝ} (nn:0≤R)
    (pos:∀e∈d.divisors,0≤t e) (coef:∀e∈d.divisors,‖w e‖≤t e)
    (l:∀e∈d.divisors,t e*‖p e‖≤R) (r:∀e∈d.divisors,t e*‖q e‖≤R):
    |(∑e∈d.divisors,w e*(p e+q e)).re|≤2*d*R:=by
  apply (Complex.abs_re_le_norm _).trans;apply (norm_sum_le ..).trans
  calc _ ≤ ∑_e∈d.divisors,(R+R):=by
         apply sum_le_sum;intro e he;rw [norm_mul]
         exact (mul_le_mul (coef e he) (norm_add_le ..) (norm_nonneg _) (pos e he)).trans
           (by rw [mul_add];exact add_le_add (l e he) (r e he))
       _ ≤ (d:ℝ)*(R+R):=by
         simp only [sum_const,nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self d) (add_nonneg nn nn)
       _ = _:=by ring

theorem mobius_scale_norm {M:ℝ} (mp:0≤M) {e:ℕ} (ep:0<e):
    ‖(μ e:ℂ)*(M:ℂ)/e‖≤M/e:=by
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg mp,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left mp (Separate.mobius_norm e)) (Nat.cast_nonneg e)

theorem four_window_abs (N:ℝ) (d:ℕ) (a:ℕ→ℂ) (f:ℕ→ℝ) {R:ℝ}
    (bound:∀u v:Bool,|windowForm (Wide.columnSlice (N/d) (sectorCols (Wide.columns N) d) u)
      (Wide.columnSlice (N/d) (sectorCols (Wide.columns N) d) v) d a f| ≤R):
    |form (Wide.columns N) d a f|≤4*R:=by
  rw [four_windows]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑_u:Bool,∑_v:Bool,R :=by
            apply sum_le_sum;intro u _
            exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum (fun v _=>bound u v))
       _ = _:=by simp;ring

end QuadraticLargeSieve.HeathBrownDyadic.Physical
