import QuadraticLargeSieve.PrimeHeathBrownIteration

/-! The mixed square-root products in Heath-Brown equations (19)–(22).
Here eᵢ=1/√Dᵢ, n=√N and u² is the reciprocal (row) growth term.
The estimates are homogeneous in the two diagonal scales U,V. -/
noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic
open Real

private theorem cross_majorant {T n u e w U V:ℝ} (w1:1≤w) (ee:0≤e) (ew:e≤w)
    (u0:0≤u) (U0:0≤U) (V0:0≤V) (sq:T^2*n^2≤w^2*U*V) :
    T*u*n*e ≤ w^2*(U*u^2+V) := by
  have a:=mul_le_mul_of_nonneg_right sq (by positivity : 0≤u^2*e^2)
  have b:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ee ew 2) (by positivity:0≤w^2*U*V*u^2)
  have l : (T*u*n*e)^2 ≤ w^4*(U*u^2*V) := by nlinarith only [a,b]
  have d:U*u^2*V≤(U*u^2+V)^2 := by
    nlinarith only [sq_nonneg (U*u^2),sq_nonneg V,mul_nonneg (mul_nonneg U0 (sq_nonneg u)) V0]
  have e':(T*u*n*e)^2≤(w^2*(U*u^2+V))^2 := l.trans (by
    convert mul_le_mul_of_nonneg_left d (by positivity:0≤w^4) using 1 <;> ring)
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact e') |>.trans' (le_abs_self _)

private theorem sqrt_add_squares {a b:ℝ} (a0:0≤a) (b0:0≤b) : √(a^2+b^2)≤a+b := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [mul_nonneg a0 b0]

theorem product_majorant {T n u e f w U V:ℝ} (t0:0≤T) (n0:0≤n) (u0:0≤u)
    (e0:0≤e) (f0:0≤f) (w1:1≤w) (ew:e≤w) (fw:f≤w) (U0:0≤U) (V0:0≤V)
    (row:T≤w^2*U) (col:T*n^2*e*f≤w^2*V) (cross:T^2*n^2≤w^2*U*V) :
    T*√(u^2+(n*e)^2)*√(u^2+(n*f)^2) ≤ 3*w^2*(U*u^2+V) := by
  have l:=sqrt_add_squares u0 (mul_nonneg n0 e0)
  have r:=sqrt_add_squares u0 (mul_nonneg n0 f0)
  have E:=cross_majorant w1 e0 ew u0 U0 V0 cross
  have F:=cross_majorant w1 f0 fw u0 U0 V0 cross
  have diag:=mul_le_mul_of_nonneg_right row (sq_nonneg u)
  calc _ ≤ T*(u+n*e)*(u+n*f) := mul_le_mul (mul_le_mul_of_nonneg_left l t0) r (by positivity) (by positivity)
       _ ≤ _ := by nlinarith only [E,F,diag,col]

/-- Equation (19) after taking reciprocal square roots of both divisor scales.
The minimum in the Poisson term is used both individually and geometrically. -/
theorem poisson_majorant {U V n u e f w:ℝ} (U0:0≤U) (V0:0≤V) (n0:0<n)
    (u0:0≤u) (e0:0<e) (f0:0<f) (w1:1≤w) (ew:e≤w) (fw:f≤w) :
    let L:= V/(n^2*e*f)
    let H:= U*e*f
    min L H *√(u^2+(n*e)^2)*√(u^2+(n*f)^2) ≤ 3*w^2*(U*u^2+V) := by
  dsimp
  let T:=min (V/(n^2*e*f)) (U*e*f)
  have l:T≤ V/(n^2*e*f):=min_le_left ..
  have h:T≤U*e*f:=min_le_right ..
  have t0:0≤T:=le_min (by positivity) (by positivity)
  have c:= (le_div_iff₀ (by positivity)).mp l
  have hi : T≤w^2*U:= h.trans (by
    have m:=mul_le_mul ew fw f0.le (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left m U0])
  apply product_majorant t0 n0.le u0 e0.le f0.le w1 ew fw U0 V0 hi
  · have unit:1≤w^2:=one_le_pow₀ w1
    exact (by nlinarith only [c]: T*n^2*e*f≤V).trans (le_mul_of_one_le_left V0 unit)
  · have p:=mul_le_mul_of_nonneg_left h (mul_nonneg t0 (sq_nonneg n))
    have q:=mul_le_mul_of_nonneg_left c U0
    have small:T^2*n^2≤U*V:=by nlinarith only [p,q]
    have big:=mul_le_mul_of_nonneg_right (one_le_pow₀ w1 (n:=2)) (mul_nonneg U0 V0)
    nlinarith only [small,big]

/-- Equation (21), using the product constraint (22). The factor D is the
allowed loss from Δ and the lower bounds on the divisor scales. -/
theorem reciprocal_majorant {U n u e f w D:ℝ} (U0:0≤U) (n0:0≤n) (u0:0≤u)
    (e0:0≤e) (f0:0≤f) (w1:1≤w) (ew:e≤w) (fw:f≤w) (d:1≤D)
    (product: U*(e*f)^2≤D) :
    (U*e*f)*√(u^2+(n*e)^2)*√(u^2+(n*f)^2) ≤ 3*w^2*(U*u^2+D*n^2) := by
  have d0:0≤D:=by linarith
  have unit:1≤w^2:=one_le_pow₀ w1
  apply product_majorant (by positivity) n0 u0 e0 f0 w1 ew fw U0 (by positivity:0≤D*n^2)
  · have p:=mul_le_mul ew fw f0 (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left p U0]
  · nlinarith only [mul_le_mul_of_nonneg_right product (sq_nonneg n),
      le_mul_of_one_le_left (mul_nonneg d0 (sq_nonneg n)) unit]
  · nlinarith only [mul_le_mul_of_nonneg_right product (mul_nonneg U0 (sq_nonneg n)),
      le_mul_of_one_le_left (mul_nonneg U0 (mul_nonneg d0 (sq_nonneg n))) unit]

end QuadraticLargeSieve.HeathBrownDyadic
