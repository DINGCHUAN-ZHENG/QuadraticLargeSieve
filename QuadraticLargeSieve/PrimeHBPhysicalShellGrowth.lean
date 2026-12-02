import QuadraticLargeSieve.PrimeHBMixedCost
import QuadraticLargeSieve.PrimeHBWindowAssembly
import QuadraticLargeSieve.PrimeHBPhysicalWindows

noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Windows

private theorem card_factor {a b c d e f:ℝ} (a0:0≤a) (b0:0≤b) (c0:0≤c) (d0:0≤d) (e0:0≤e) (f0:0≤f) (ac:a≤c) (bd:b≤d):
    √(b*e)*√(a*f)≤√(c*d)*(√e*√f) := by
  rw [Real.sqrt_mul b0,Real.sqrt_mul a0,Real.sqrt_mul c0]
  have h:=mul_le_mul (Real.sqrt_le_sqrt ac) (Real.sqrt_le_sqrt bd) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have le:=mul_le_mul_of_nonneg_right h (mul_nonneg (Real.sqrt_nonneg e) (Real.sqrt_nonneg f))
  nlinarith only [le]

theorem smoothed_growth {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀W:Windows,W.fst.card≤W.lo→W.snd.card≤W.hi→
    ∀(a c:ℕ→ℂ)(M X:ℝ)(g e:ℕ),0<M→0<X→0<g→0<e→
    X≤W.N→X≤W.L→(W.N:ℝ)≤4*X→(W.L:ℝ)≤4*X →
    let U:ℝ:=(W.M:ℝ)^(ξ-1/2)
    let Z:ℝ:=(W.M:ℝ)*max (W.N:ℝ) W.L
    let E:=√(normSq W.left a)*√(normSq W.right c)
    W.total a c Quartic.rawR (fun d b=>Real.log (directScale g M d b)) 0 0
      ≤ C*Z^ε*(√M*U+X)*E ∧
    (M/e)*W.total (halfColumn a) (halfColumn c) Quartic.rawR
       (fun d b=>Real.log (reciprocalScale e M d b)) (-1/2) (-1/2)
      ≤ C*Z^ε*(√(M/e)*U+M/e)*E := by
  obtain ⟨A,pa,stat⟩:=mixed_cost_growth xp grow ep
  obtain ⟨H,ph,physical⟩:=physical_window_bounds
  refine ⟨24*H*A,by positivity,?_⟩
  intro W left right a c M X g e mp x0 gp epos xn xl nx lx
  have bp:0<(W.M:ℝ):=by exact_mod_cast W.row_pos
  have lo:1≤(W.lo:ℝ):=by exact_mod_cast W.lo_pos
  have hi:1≤(W.hi:ℝ):=by exact_mod_cast W.hi_pos
  have g1:1≤(g:ℝ):=by exact_mod_cast gp
  have pp:0<M/(e:ℝ):=by positivity
  let Z:ℝ:=(W.M:ℝ)*max (W.N:ℝ) W.L
  let E:=√(normSq W.left a)*√(normSq W.right c)
  let J:=√((W.lo:ℝ)*W.hi)
  let u:ℝ:=(W.M:ℝ)^(ξ-1/2)
  let G:=√((W.M:ℝ)^ξ+2*(W.N:ℝ)/W.lo)*√((W.M:ℝ)^ξ+2*(W.L:ℝ)/W.hi)
  have z:0≤Z:=mul_nonneg bp.le ((Nat.cast_nonneg W.N).trans (le_max_left ..))
  have en:0≤E:=by dsimp [E];positivity
  have j0:0≤J:=Real.sqrt_nonneg _
  have g0:0≤G:=by dsimp [G];positivity
  have cards:=card_factor (Nat.cast_nonneg W.fst.card) (Nat.cast_nonneg W.snd.card)
    (Nat.cast_nonneg W.lo) (Nat.cast_nonneg W.hi) (energy_nonneg W.left a) (energy_nonneg W.right c)
    (by exact_mod_cast left) (by exact_mod_cast right)
  have cost:W.cost a c≤A*Z^ε*G*(J*E):=(stat W a c).trans (mul_le_mul_of_nonneg_left cards (by positivity))
  obtain ⟨pr,du⟩:=physical W a c M g e mp gp epos
  let lp:=min 1 ((g:ℝ)*(W.lo*W.hi)*√((W.M:ℝ)/M))⁻¹
  let ld:=min ((√(W.N:ℝ))⁻¹*(√(W.L:ℝ))⁻¹) ((W.lo:ℝ)*W.hi*√((W.M:ℝ)*M/e))⁻¹
  have lp0:0≤lp:=by dsimp [lp];positivity
  have ld0:0≤ld:=by dsimp [ld];positivity
  have hp':lp*J*G≤24*(√M*u+X):=by
    have h:=weighted_primal_scale (ξ:=ξ) mp bp x0 nx lx lo hi g1
    dsimp [lp,J,G,u];rw [show (g:ℝ)*((W.lo:ℝ)*W.hi)=g*W.lo*W.hi by ring];convert h using 1 <;> ring
  have hd':(M/e)*ld*J*G≤24*(√(M/e)*u+M/e):=by
    have h:=weighted_dual_scale (ξ:=ξ) pp bp x0 xn xl nx lx lo hi
    dsimp [ld,J,G,u];rw [show (W.M:ℝ)*M/e=(W.M:ℝ)*(M/e) by ring];convert h using 1 <;> ring
  have out (v t R:ℝ) (vp:0≤v) (tp:0≤t) (k:v*t*J*G≤24*R) :
      v*(H*t*W.cost a c)≤24*H*A*Z^ε*R*E:=by
    have h:=mul_le_mul_of_nonneg_left cost (mul_nonneg vp (mul_nonneg ph.le tp))
    have h':=mul_le_mul_of_nonneg_right k (by positivity:0≤H*A*Z^ε*E)
    nlinarith only [h,h']
  refine ⟨pr.trans ?_,(mul_le_mul_of_nonneg_left du pp.le).trans ?_⟩
  · simpa only [one_mul] using out 1 lp (√M*u+X) zero_le_one lp0 (by simpa only [one_mul] using hp')
  · exact out (M/e) ld _ pp.le ld0 hd'

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Windows
