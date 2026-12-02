import QuadraticLargeSieve.PrimeHBCoprimeGram

/-! A single small power bounds all four square-root costs after dyadic
column contraction, including empty or sub-unit cutoff windows. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

theorem budget_mono (M:ℕ) {X Y:ℕ} (h:X≤Y):budget M X≤budget M Y:=by
  have c:count X≤count Y:=by unfold count;gcongr
  have e:envelope M X≤envelope M Y:=by
    apply max_le (le_max_left ..)
    apply max_le ((by exact_mod_cast h : (X:ℝ)≤Y).trans ((le_max_left ..).trans (le_max_right ..)))
    apply Finset.sup'_le;intro j hj;exact B_envelope ((Nat.le_of_lt_succ (mem_range.mp hj)).trans h)
  exact mul_le_mul (by exact_mod_cast c) e (envelope_nonnegative ..) (Nat.cast_nonneg _)

theorem scaled_budget {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε):
    ∃A:ℝ,0<A ∧ ∀M N X:ℕ,0<M→0<N→X≤2*N→
      budget M X≤A*((M:ℝ)*N)^ε*((M:ℝ)^ξ+X):=by
  obtain ⟨A,pa,bound⟩:=budget_growth xp grow ep
  refine ⟨2*A*(2:ℝ)^ε,by positivity,?_⟩;intro M N X mp np le
  let Y:=max X 1
  have yp:0<Y:=by dsimp [Y];omega
  have ys:Y≤2*N:=max_le le (by omega)
  have mi:1≤(M:ℝ):=by exact_mod_cast mp
  have pow:1≤(M:ℝ)^ξ:=Real.one_le_rpow mi (by linarith)
  have Ybound:(Y:ℝ)≤X+1:=by exact_mod_cast (show Y≤X+1 by dsimp [Y];omega)
  have scale:((M:ℝ)*Y)^ε≤(2:ℝ)^ε*((M:ℝ)*N)^ε:=by
    rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ ep.le
    calc _≤(M:ℝ)*(2*N):=mul_le_mul_of_nonneg_left (by exact_mod_cast ys) (Nat.cast_nonneg _)
         _=_:=by ring
  apply ((budget_mono M (le_max_left ..)).trans (bound M Y mp yp)).trans
  have y:(M:ℝ)^ξ+Y≤2*((M:ℝ)^ξ+X):=by linarith [Nat.cast_nonneg (α:=ℝ) X]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left scale pa.le) y (by positivity) (by positivity)).trans_eq (by ring)

theorem row_cost_growth {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε):
    ∃A:ℝ,0<A ∧ ∀{M N lo hi:ℕ},0<M→0<N→∀{J K P Q:Finset ℕ},P⊆block N→Q⊆block N→∀a c:ℕ→ℂ,
      gramCost M N N lo hi J K P Q a c≤
        A*((M:ℝ)*N)^ε*
        (Real.sqrt ((M:ℝ)^ξ+((2*N/lo:ℕ):ℝ))*Real.sqrt ((M:ℝ)^ξ+((2*N/hi:ℕ):ℝ)))*
        (Real.sqrt ((K.card:ℝ)*normSq P a)*Real.sqrt ((J.card:ℝ)*normSq Q c)):=by
  let δ:=ε/2
  have dp:0<δ:=by dsimp [δ];positivity
  obtain ⟨A,pa,bound⟩:=scaled_budget xp grow dp
  obtain ⟨C,pc,tau⟩:=squarefree_mass dp
  refine ⟨A*C*2^δ,by positivity,?_⟩;intro M N lo hi mp np J K P Q ps qs a c
  let Z:ℝ:=(M:ℝ)*N
  have Zp:0<Z:=mul_pos (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr np)
  have bz (k:ℕ):budget M (2*N/k)≤A*Z^δ*((M:ℝ)^ξ+((2*N/k:ℕ):ℝ)):=bound M N _ mp np (Nat.div_le_self ..)
  have m:1≤(M:ℝ):=by exact_mod_cast mp
  have amp:(2*(N:ℝ))^δ≤(2:ℝ)^δ*Z^δ:=by
    rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) Zp.le]
    exact Real.rpow_le_rpow (by positivity) (by dsimp [Z];gcongr;exact le_mul_of_one_le_left (by positivity) m) dp.le
  have tm (V T:Finset ℕ) (s:V⊆block N) (b:ℕ→ℂ):(T.card:ℝ)*tauEnergy V b≤
      (C*2^δ*Z^δ)*(T.card*normSq V b):=by
    apply (mul_le_mul_of_nonneg_left (tau N V s b) (Nat.cast_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left amp pc.le)
        (energy_nonneg V b)) (Nat.cast_nonneg _)).trans_eq
    ring
  have b1:=Real.sqrt_le_sqrt (bz lo);have b2:=Real.sqrt_le_sqrt (bz hi)
  have q1:=Real.sqrt_le_sqrt (tm P K ps a);have q2:=Real.sqrt_le_sqrt (tm Q J qs c)
  unfold gramCost
  apply (mul_le_mul (mul_le_mul b1 b2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul q1 q2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)).trans_eq
  have z:Z^δ*Z^δ=Z^ε:=by rw [←Real.rpow_add Zp];congr 1;dsimp [δ];ring
  let s:=Real.sqrt (A*Z^δ)
  let t:=Real.sqrt (C*2^δ*Z^δ)
  have sa:s^2=A*Z^δ:=Real.sq_sqrt (by positivity)
  have ta:t^2=C*2^δ*Z^δ:=Real.sq_sqrt (by positivity)
  rw [Real.sqrt_mul (by positivity:0≤A*Z^δ),Real.sqrt_mul (by positivity:0≤A*Z^δ),
    Real.sqrt_mul (by positivity:0≤C*2^δ*Z^δ),Real.sqrt_mul (by positivity:0≤C*2^δ*Z^δ)]
  change (s*_*(s*_))*(t*_*(t*_))=(_*Z^ε*_)*_
  have pack (x y u v:ℝ):(s*x*(s*y))*(t*u*(t*v))=s^2*t^2*(x*y)*(u*v):=by ring
  rw [pack,sa,ta,←z];ring

end QuadraticLargeSieve.HeathBrownDyadic.Separate
