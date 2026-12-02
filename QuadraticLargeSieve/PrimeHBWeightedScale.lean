import QuadraticLargeSieve.PrimeHBSectorErrors
/-! Numerical estimates for a smoothed Jacobi correlation window after
the genuine two operator norms have been bounded using the current growth
exponent. The two column windows may have different widths. -/
noncomputable section
open Real
namespace QuadraticLargeSieve.HeathBrownDyadic

private theorem reciprocal_unit {d:ℝ} (one:1≤d) : 1/√d≤1 := by
  apply (div_le_one (Real.sqrt_pos.mpr (zero_lt_one.trans_le one))).mpr
  simpa using Real.sqrt_le_sqrt one

private theorem root_dom {X A d:ℝ} (xp:0<X) (dp:0<d) (cap:A≤4*X) (u:ℝ) :
    √(u^2+2*A/d)≤√(u^2+(√(8*X)*(1/√d))^2) := by
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  rw [mul_pow, div_pow,one_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt dp.le]
  rw [←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) dp.le

/-- Genuine dual scale: the factor outside the min is M/e in the
application. Here that ratio is the positive variable P. -/
theorem weighted_dual_scale {P B A L X d e ξ:ℝ} (pp:0<P) (bp:0<B) (xp:0<X)
    (xa:X≤A) (xl:X≤L) (ax:A≤4*X) (lx:L≤4*X) (d1:1≤d) (e1:1≤e) :
    P*min ((√A)⁻¹*(√L)⁻¹) (d*e*√(B*P))⁻¹*√(d*e)*
       √(B^ξ+2*A/d)*√(B^ξ+2*L/e)
      ≤24*(√P*B^(ξ-1/2)+P) := by
  have dp:0<d:=zero_lt_one.trans_le d1
  have ep:0<e:=zero_lt_one.trans_le e1
  let u:=√(B^ξ)
  have ub:u^2=B^ξ:=Real.sq_sqrt (by positivity)
  let a:=1/√d
  let b:=1/√e
  let n:=√(8*X)
  let U:=√P/√B
  have Apos:=xp.trans_le xa;have Lpos:=xp.trans_le xl
  have up:0≤U:=by dsimp [U];positivity
  have ap:0<a:=by dsimp [a];positivity
  have eb:0<b:=by dsimp [b];positivity
  have nz:0<n:=Real.sqrt_pos.mpr (by positivity)
  have nu:n^2=8*X:=Real.sq_sqrt (by positivity)
  let T:=min (P/(n^2*a*b)) (U*a*b)
  have tn:0≤T:=le_min (by positivity) (by positivity)
  have po:=poisson_majorant up pp.le nz (Real.sqrt_nonneg (B^ξ)) ap eb (le_refl 1)
    (reciprocal_unit d1) (reciprocal_unit e1)
  change T*√(u^2+(n*a)^2)*√(u^2+(n*b)^2)≤3*1^2*(U*u^2+P) at po
  have char:U*u^2=√P*B^(ξ-1/2):=by dsimp [U];rw [ub,Real.rpow_sub bp,←Real.sqrt_eq_rpow];ring
  have i: (√A)⁻¹*(√L)⁻¹≤1/X:=by
    rw [←mul_inv,one_div]
    apply inv_anti₀ xp
    calc X=√X*√X := (Real.mul_self_sqrt xp.le).symm
         _≤_:=mul_le_mul (Real.sqrt_le_sqrt xa) (Real.sqrt_le_sqrt xl) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have first:P*min ((√A)⁻¹*(√L)⁻¹) (d*e*√(B*P))⁻¹*√(d*e) ≤8*T:=by
    unfold T;conv_rhs => rw [mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((min_le_left ((√A)⁻¹*(√L)⁻¹) (d*e*√(B*P))⁻¹).trans i) pp.le) (Real.sqrt_nonneg (d*e))
      apply h.trans_eq
      rw [nu,Real.sqrt_mul dp.le]
      dsimp [a,b];field_simp
    · have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ((√A)⁻¹*(√L)⁻¹) (d*e*√(B*P))⁻¹) pp.le) (Real.sqrt_nonneg (d*e))
      apply h.trans
      have eq:P*(d*e*√(B*P))⁻¹*√(d*e)=U*a*b:=by
        dsimp [U,a,b];rw [Real.sqrt_mul bp.le,Real.sqrt_mul dp.le]
        have e':=Real.sq_sqrt ep.le;have d':=Real.sq_sqrt dp.le;have p':=Real.sq_sqrt pp.le
        field_simp
        ring_nf
        simp only [p',e',d']
        ring
      rw [eq];nlinarith only [mul_nonneg (mul_nonneg up ap.le) eb.le]
  have l:=root_dom xp dp ax u;have r:=root_dom xp ep lx u
  rw [←ub]
  calc _≤(8*T)*√(u^2+(n*a)^2)*√(u^2+(n*b)^2):=mul_le_mul (mul_le_mul first l (Real.sqrt_nonneg _) (by positivity)) r (Real.sqrt_nonneg _) (by positivity)
       _≤8*(3*1^2*(U*u^2+P)):=by nlinarith only [po]
       _=_:=by rw [char];ring

/-- Real-space error: the additional positive integer g only improves
the reciprocal half of the Gaussian min. -/
theorem weighted_primal_scale {M B A L X d e g ξ:ℝ} (mp:0<M) (bp:0<B) (xp:0<X)
    (ax:A≤4*X) (lx:L≤4*X) (d1:1≤d) (e1:1≤e) (g1:1≤g) :
    min 1 (g*d*e*√(B/M))⁻¹*√(d*e)*√(B^ξ+2*A/d)*√(B^ξ+2*L/e)
      ≤ 24*(√M*B^(ξ-1/2)+X) := by
  have dp:0<d:=zero_lt_one.trans_le d1
  have ep:0<e:=zero_lt_one.trans_le e1
  have gp:0<g:=zero_lt_one.trans_le g1
  let u:=√(B^ξ)
  let n:=√(8*X)
  let a:=1/√d
  let b:=1/√e
  let U:=√M/√B
  have ub:u^2=B^ξ:=Real.sq_sqrt (by positivity)
  have nu:n^2=8*X:=Real.sq_sqrt (by positivity)
  have ap:0<a:=by dsimp [a];positivity
  have eb:0<b:=by dsimp [b];positivity
  have nz:0<n:=Real.sqrt_pos.mpr (by positivity)
  have up:0≤U:=by dsimp [U];positivity
  let T:=min ((8*X)/(n^2*a*b)) (U*a*b)
  have tn:0≤T:=le_min (by positivity) (by positivity)
  have po:=poisson_majorant up (by positivity:0≤8*X) nz (Real.sqrt_nonneg (B^ξ)) ap eb
    (le_refl 1) (reciprocal_unit d1) (reciprocal_unit e1)
  change T*√(u^2+(n*a)^2)*√(u^2+(n*b)^2)≤3*1^2*(U*u^2+8*X) at po
  have char:U*u^2=√M*B^(ξ-1/2):=by dsimp [U];rw [ub,Real.rpow_sub bp,←Real.sqrt_eq_rpow];ring
  have first:min 1 (g*d*e*√(B/M))⁻¹*√(d*e)≤T:=by
    apply le_min
    · apply (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg (d*e))).trans_eq
      rw [one_mul,nu,Real.sqrt_mul dp.le];dsimp [a,b];field_simp
    · have h:=mul_le_mul_of_nonneg_right (min_le_right 1 (g*d*e*√(B/M))⁻¹) (Real.sqrt_nonneg (d*e))
      apply h.trans
      have anti:(g*d*e*√(B/M))⁻¹≤(d*e*√(B/M))⁻¹:=by
        apply inv_anti₀ (by positivity)
        nlinarith only [le_mul_of_one_le_left (by positivity:0≤d*e*√(B/M)) g1]
      apply (mul_le_mul_of_nonneg_right anti (Real.sqrt_nonneg _)).trans_eq
      dsimp [U,a,b];rw [Real.sqrt_div bp.le,Real.sqrt_mul dp.le]
      have e':=Real.sq_sqrt ep.le;have d':=Real.sq_sqrt dp.le
      field_simp
      ring_nf
      simp only [d',e']
  have l:=root_dom xp dp ax u;have r:=root_dom xp ep lx u
  rw [←ub]
  calc _≤T*√(u^2+(n*a)^2)*√(u^2+(n*b)^2):=mul_le_mul (mul_le_mul first l (Real.sqrt_nonneg _) tn) r (Real.sqrt_nonneg _) (by positivity)
       _≤3*1^2*(U*u^2+8*X):=po
       _≤_:=by rw [char];nlinarith only [mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_pos_of_pos bp (ξ-1/2)).le]

end QuadraticLargeSieve.HeathBrownDyadic
