import QuadraticLargeSieve.PrimeAdditiveSieveParseval
import QuadraticLargeSieve.PrimeAdditiveSieveSampling
import QuadraticLargeSieve.PrimeAdditiveSieveFractions
import Mathlib.Analysis.Real.Pi.Bounds

/-! An additive large sieve for arbitrary complex coefficients, proved by
one-dimensional Sobolev sampling and exact Fourier orthogonality. -/
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators RealInnerProductSpace
namespace QuadraticLargeSieve.AdditiveSieve

private theorem young (u v Y:ℝ) (hy:0<Y) : 2*u*v ≤ Y*u^2+Y⁻¹*v^2 := by
  apply (mul_le_mul_iff_of_pos_left hy).mp
  calc Y*(2*u*v) ≤ (Y*u)^2+v^2 := by nlinarith [sq_nonneg (Y*u-v)]
       _ = _ := by field_simp

theorem farey_sharp (X Y:ℕ) (hx:0<X) (hy:0<Y) (D A:Finset ℕ)
    (db:∀d∈D,d≤X) (ab:∀n∈A,n≤Y) (a:ℕ→ℂ) :
    (∑d∈D,∑u∈residues d, ‖poly A a ((u:ℝ)/d)‖^2) ≤
      (2*(X:ℝ)^2+(2+8*Real.pi^2)*Y)*(∑n∈A,‖a n‖^2) := by
  let P:=poly A a
  let b (n:ℕ):=a n * rate n
  let Q:=poly A b
  let S:ℝ:=∑n∈A,‖a n‖^2
  let V:ℝ:=(Y:ℝ)
  have vx:0<(X:ℝ):=by exact_mod_cast hx
  have vp:0<V:=by dsimp [V];exact_mod_cast hy
  let δ:ℝ:=1/(X:ℝ)^2
  have hd:0<δ:=by dsimp [δ];positivity
  have h1:δ≤1:= (div_le_one (sq_pos_of_pos vx)).mpr (by
    have z:(1:ℝ)≤X:=by exact_mod_cast hx
    nlinarith)
  have pc:Continuous P:=poly_cont ..
  have qc:Continuous Q:=poly_cont ..
  let F (x:ℝ) := ‖P x‖^2
  let H (x:ℝ) := ‖Q x‖^2
  let G (x:ℝ) := V*F x+V⁻¹*H x
  let Dv (x:ℝ) := 2 * @inner ℝ ℂ _ (P x) (Q x)
  have fc:Continuous F:=pc.norm.pow _
  have hc:Continuous H:=qc.norm.pow _
  have gc:Continuous G:=(continuous_const.mul fc).add (continuous_const.mul hc)
  have dv:Continuous Dv:=continuous_const.mul (pc.inner qc)
  have fn (x:ℝ):0≤F x:=sq_nonneg _
  have hn (x:ℝ):0≤H x:=sq_nonneg _
  have gn (x:ℝ):0≤G x:=add_nonneg (mul_nonneg vp.le (fn _)) (mul_nonneg (inv_pos.mpr vp).le (hn _))
  have dn (x:ℝ):-Dv x≤G x:=by
    have l:=abs_le.mp (abs_real_inner_le_norm (P x) (Q x))
    exact le_trans (by change -(2 * @inner ℝ ℂ _ (P x) (Q x)) ≤ _;linarith only [l.1] : -Dv x≤2*‖P x‖*‖Q x‖) (young _ _ _ vp)
  have s:=separated_sampling (nodes D) point δ hd h1 (fun _ h=>(node_bounds h).1)
    (fun _ h=>(node_bounds h).2) (node_separation db) F Dv G fc dv gc fn gn dn
    (fun x=>(poly_deriv A a x).norm_sq)
  have fI:(∫x in (0:ℝ)..2,F x)=2*S:=parseval A a
  have hI:(∫x in (0:ℝ)..2,H x)≤2*(2*Real.pi*V)^2*S:=by
    rw [show (∫x in (0:ℝ)..2,H x)=2*∑n∈A,‖b n‖^2 from parseval A b, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have nb:(n:ℝ)≤V:=by dsimp [V];exact_mod_cast ab n hn
    have r:=mul_le_mul_of_nonneg_left nb (by positivity:0≤2*Real.pi)
    change ‖a n * rate n‖^2 ≤ _
    rw [norm_mul,rate_norm,mul_pow,mul_comm (‖a n‖^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 2) (sq_nonneg _)
  have gI:(∫x in (0:ℝ)..2,G x) ≤ (2+8*Real.pi^2)*V*S:=by
    unfold G
    rw [intervalIntegral.integral_add ((fc.const_mul V).intervalIntegrable ..)
      ((hc.const_mul V⁻¹).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,fI]
    calc _ ≤ V*(2*S)+V⁻¹*(2*(2*Real.pi*V)^2*S) := by gcongr
         _ = _ := by field_simp; ring
  rw [fI,nodes_sum] at s
  apply (mul_le_mul_iff_of_pos_left hd).mp
  calc _ ≤ 2*S+δ*(∫x in (0:ℝ)..2,G x) := s
       _ ≤ 2*S+δ*((2+8*Real.pi^2)*V*S) := by gcongr
       _ = _ := by dsimp [δ,V];field_simp;ring

theorem farey (X Y:ℕ) (hx:0<X) (hy:0<Y) (D A:Finset ℕ)
    (db:∀d∈D,d≤X) (ab:∀n∈A,n≤Y) (a:ℕ→ℂ) :
    (∑d∈D,∑u∈residues d, ‖poly A a ((u:ℝ)/d)‖^2) ≤
      100*((X:ℝ)^2+Y)*(∑n∈A,‖a n‖^2) := by
  apply (farey_sharp X Y hx hy D A db ab a).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have p:=Real.pi_lt_d4
  have pos:=Real.pi_pos
  have hc:2+8*Real.pi^2≤100:=by nlinarith [mul_nonneg (sub_nonneg.mpr p.le) (show 0≤3.1416+Real.pi by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg Y:0≤(Y:ℝ)),sq_nonneg (X:ℝ)]

end QuadraticLargeSieve.AdditiveSieve
