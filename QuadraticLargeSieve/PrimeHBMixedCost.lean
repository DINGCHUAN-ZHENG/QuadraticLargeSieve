import QuadraticLargeSieve.PrimeHBGramCost
import QuadraticLargeSieve.PrimeHBGaussianWindowErrors
import QuadraticLargeSieve.PrimeHBWeightedScale

noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

/-- Rectangular Gram cost for two genuine dyadic column windows. The
larger width enters only the harmless small-power loss. -/
theorem mixed_cost_growth {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀W:Windows,∀a c:ℕ→ℂ,
      W.cost a c≤C*((W.M:ℝ)*max (W.N:ℝ) W.L)^ε*
        (√((W.M:ℝ)^ξ+2*(W.N:ℝ)/W.lo)*√((W.M:ℝ)^ξ+2*(W.L:ℝ)/W.hi))*
        (√((W.snd.card:ℝ)*normSq W.left a)*√((W.fst.card:ℝ)*normSq W.right c)):=by
  let η:=ε/2
  have pos:0<η:=by dsimp [η];positivity
  obtain ⟨A,ap,b⟩:=scaled_budget xp grow pos
  obtain ⟨D,dp,tau⟩:=squarefree_mass pos
  refine ⟨A*D*2^η,by positivity,?_⟩
  intro W a c
  let Z:ℝ:=(W.M:ℝ)*max (W.N:ℝ) W.L
  have mi:1≤(W.M:ℝ):=by exact_mod_cast W.row_pos
  have ni:0<(W.N:ℝ):=by exact_mod_cast W.left_pos
  have li:0<(W.L:ℝ):=by exact_mod_cast W.right_pos
  have Zp:0<Z:=mul_pos (zero_lt_one.trans_le mi) (ni.trans_le (le_max_left ..))
  have bz (n d:ℕ) (np:0<n) (h:0<d) (nb:(n:ℝ)≤max (W.N:ℝ) W.L):
      budget W.M (2*n/d)≤A*Z^η*((W.M:ℝ)^ξ+2*(n:ℝ)/d):=by
    apply (b _ _ _ W.row_pos np (Nat.div_le_self ..)).trans
    have sz:=Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left nb (Nat.cast_nonneg W.M)) pos.le
    have ub:((2*n/d:ℕ):ℝ)≤2*(n:ℝ)/d:=by
      apply (le_div_iff₀ (by exact_mod_cast h)).mpr
      exact_mod_cast (Nat.div_mul_le_self (2*n) d)
    exact mul_le_mul (mul_le_mul_of_nonneg_left sz ap.le) (add_le_add_right ub _)
      (by positivity) (by positivity)
  have mass (n:ℕ) (P S:Finset ℕ) (v:ℕ→ℂ) (sub:P⊆block n) (nb:(n:ℝ)≤max (W.N:ℝ) W.L):
      (S.card:ℝ)*tauEnergy P v≤(D*2^η*Z^η)*(S.card*normSq P v):=by
    have nz:(n:ℝ)≤Z:=nb.trans (le_mul_of_one_le_left (ni.le.trans (le_max_left ..)) mi)
    have amp:(2*(n:ℝ))^η≤(2:ℝ)^η*Z^η:=by
      rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) Zp.le]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left nz (by norm_num)) pos.le
    apply (mul_le_mul_of_nonneg_left (tau n P sub v) (Nat.cast_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left amp dp.le)
      (energy_nonneg P v)) (Nat.cast_nonneg _)).trans_eq
    ring
  have b1:=Real.sqrt_le_sqrt (bz W.N W.lo W.left_pos W.lo_pos (le_max_left ..))
  have b2:=Real.sqrt_le_sqrt (bz W.L W.hi W.right_pos W.hi_pos (le_max_right ..))
  have t1:=Real.sqrt_le_sqrt (mass W.N W.left W.snd a W.left_in (le_max_left ..))
  have t2:=Real.sqrt_le_sqrt (mass W.L W.right W.fst c W.right_in (le_max_right ..))
  unfold Windows.cost gramCost
  apply (mul_le_mul (mul_le_mul b1 b2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul t1 t2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)).trans_eq
  have z:Z^η*Z^η=Z^ε:=by rw [←Real.rpow_add Zp];congr 1;dsimp [η];ring
  let s:=√(A*Z^η)
  let t:=√(D*2^η*Z^η)
  have sa:s^2=A*Z^η:=Real.sq_sqrt (by positivity)
  have ta:t^2=D*2^η*Z^η:=Real.sq_sqrt (by positivity)
  rw [Real.sqrt_mul (by positivity:0≤A*Z^η),Real.sqrt_mul (by positivity:0≤A*Z^η),
    Real.sqrt_mul (by positivity:0≤D*2^η*Z^η),Real.sqrt_mul (by positivity:0≤D*2^η*Z^η)]
  change (s*_*(s*_))*(t*_*(t*_))=(_*Z^ε*_)*_
  have pack (x y u v:ℝ):(s*x*(s*y))*(t*u*(t*v))=s^2*t^2*(x*y)*(u*v):=by ring
  rw [pack,sa,ta,←z];ring

end QuadraticLargeSieve.HeathBrownDyadic.Separate
