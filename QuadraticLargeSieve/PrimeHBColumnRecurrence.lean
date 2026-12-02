import QuadraticLargeSieve.PrimeHBLargeGCDControls
import QuadraticLargeSieve.PrimeHBColumnScales
import QuadraticLargeSieve.PrimeHBFrozenRecursion

/-! Combining the actual small-gcd forms with the real-column-length,
large-gcd descent. All constants are independent of the intermediate
column length and all original gcd conditions are kept. -/
noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def SmallKernelFor (sector:ℝ→ℝ→ℕ→ℕ→ℝ) (ξ:ℝ) : Prop := ∀ε:ℝ,0<ε → ∃C:ℝ,0<C ∧
  ∀ (M x:ℝ) (K d:ℕ), 1≤x → x≤M → 1≤d → (d:ℝ)<x →
    x^2/M*(M*x)^ε < K → (K:ℝ)≤M/(M*x)^ε →
    sector M x K d ≤ C*(d:ℝ)^4*(M*x)^ε*(M+x+√M*(K:ℝ)^(ξ-1/2)+√M*x/√(K:ℝ))

def LargeGcdStepFor (sector:ℝ→ℝ→ℕ→ℕ→ℝ) : Prop := ∀ε:ℝ,0<ε → ∃A:ℝ,1≤A ∧
  ∀(M x:ℝ)(K D:ℕ), 0<M → 0≤x → 0<D →
  ∃y:ℝ,0≤y ∧ y≤x/D ∧ B M x K≤A*x^ε*B M y K+2*(∑d∈Icc 1 D,sector M x K d)

theorem frozen_step {sector:ℝ→ℝ→ℕ→ℕ→ℝ} {ξ η:ℝ} (lo:1≤ξ) (hi:ξ≤2) (ep:0<η)
    (gcd:LargeGcdStepFor sector) (kernel:SmallKernelFor sector ξ) :
    ∃H:ℝ,1≤H ∧ ∀{M N:ℝ},1≤M→1≤N→M≤N^2 →
      4*N*(M*N)^η≤M →
      ∃K:ℕ,(K:ℝ)≤M ∧ ∀{x:ℝ}{D:ℕ},0<D → (D:ℝ)<x→x≤N→
        ∃y:ℝ,0≤y ∧ y≤x/D ∧ B M x K ≤ H*((M*N)^η)^3*
         (B M y K+(D:ℝ)^5*(M+M^(1-ξ)*N^(2*ξ-1))) := by
  obtain ⟨A,a1,large⟩:=gcd η ep
  obtain ⟨C,c,small⟩:=kernel η ep
  let H:=max A (24*C)
  have ha:A≤H:=le_max_left ..;have hc:24*C≤H:=le_max_right ..
  refine ⟨H,a1.trans ha,?_⟩
  intro M N m1 n1 wide hard
  have mp:0<M:=zero_lt_one.trans_le m1
  have np:0<N:=zero_lt_one.trans_le n1
  let t:ℝ:=(M*N)^η
  have t1:1≤t:=Real.one_le_rpow (one_le_mul_of_one_le_of_one_le m1 n1) ep.le
  have tp:0<t:=zero_lt_one.trans_le t1
  obtain ⟨K,kl,kh,kt⟩:=choose_kernel mp np wide t1 hard
  have KM:(K:ℝ)≤M:=kt.trans (div_le_self mp.le (by linarith))
  refine ⟨K,KM,?_⟩
  intro x D Dp dx xN
  have x1:1≤x:=(by exact_mod_cast Dp: (1:ℝ)≤D).trans dx.le
  have xp:0<x:=zero_lt_one.trans_le x1
  have NM:N≤M:= (by nlinarith only [le_mul_of_one_le_right np.le t1,Nat.zero_le 0,np.le] : N≤4*N*t).trans hard
  have xc:(M*x)^η≤t:=Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left xN mp.le) ep.le
  have xK:x^2/M*(M*x)^η<K:= (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ xp.le xN 2) mp.le) xc (by positivity) (by positivity)).trans_lt kl
  have kx:(K:ℝ)≤M/(M*x)^η:=kt.trans (div_le_div_of_nonneg_left mp.le (by positivity) (by linarith))
  obtain ⟨y,y0,ys,f⟩:=large M x K D mp xp.le Dp
  let U:=M+M^(1-ξ)*N^(2*ξ-1)
  have up:0≤U:=by dsimp [U];positivity
  have g:=optimized_error mp np t1 lo hi NM kl.le kh
  have local' : M+x+√M*(K:ℝ)^(ξ-1/2)+√M*x/√(K:ℝ) ≤12*t^2*U:=by
    apply le_trans _ g
    gcongr
  have err: (∑d∈Icc 1 D,sector M x K d)≤(D:ℝ)^5*(C*t*(12*t^2*U)):=by
    apply sum_delta_four _ _ _ (by positivity)
    intro d hd
    have gd:=(mem_Icc.mp hd)
    apply (small M x K d x1 (xN.trans NM) gd.1 (lt_of_le_of_lt (by exact_mod_cast gd.2) dx) xK kx).trans
    calc _≤ C*(d:ℝ)^4*t*(12*t^2*U) := by gcongr
         _=_:=by ring
  have yn:=B_nonnegative y mp K
  have xt:x^η≤t:=Real.rpow_le_rpow xp.le (le_mul_of_one_le_left xp.le m1 |>.trans (mul_le_mul_of_nonneg_left xN mp.le)) ep.le
  have t3:t≤t^3:=by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ t1 (n:=2)) tp.le]
  refine ⟨y,y0,ys,f.trans ?_⟩
  have bound:=add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul ha (xt.trans t3) (by positivity) (by linarith)) yn) (mul_le_mul_of_nonneg_left err (by norm_num:0≤(2:ℝ)))
  apply bound.trans
  have s:=mul_le_mul_of_nonneg_right hc (by positivity:0≤t^3*(D:ℝ)^5*U)
  change H*t^3*B M y K + 2*((D:ℝ)^5*(C*t*(12*t^2*U))) ≤ H*t^3*(B M y K+(D:ℝ)^5*U)
  nlinarith only [s]

end QuadraticLargeSieve.HeathBrownDyadic.Wide
