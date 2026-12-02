import QuadraticLargeSieve.PrimeHBColumnRecurrence
import QuadraticLargeSieve.PrimeHBWideComparison
import QuadraticLargeSieve.PrimeHeathBrownInitial

/-! Lemma 7: after the original arithmetic small-gcd estimate, there
is no remaining maximization, choice of truncations or limiting
operator argument in the exponent improvement. -/
noncomputable section
open Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

private theorem frozen_bound {sector:ℝ→ℝ→ℕ→ℕ→ℝ} {ξ η:ℝ} (lo:1≤ξ) (hi:ξ≤2) (ep:0<η)
    (gcd:LargeGcdStepFor sector) (kernel:SmallKernelFor sector ξ) (R:ℕ) (Rp:0<R):
    ∃A:ℝ,0<A ∧ ∀{M N:ℕ},0<M→0<N→(M:ℝ)≤(N:ℝ)^2 →
      4*(N:ℝ)*((M:ℝ)*N)^η≤M →
      HeathBrownDyadic.B M N ≤ A*((M:ℝ)*N)^(3*R*η+5/(R:ℝ))*
        ((M:ℝ)+(M:ℝ)^(1-ξ)*(N:ℝ)^(2*ξ-1)) := by
  obtain ⟨H,h1,S⟩:=frozen_step lo hi ep gcd kernel
  let Q:=2*Real.exp (4*π)
  let A:=Q*(2*H)^R*(2*Real.exp 1+1)*32
  have hpos:0<H:=zero_lt_one.trans_le h1
  have qp:0<Q:=by dsimp [Q];positivity
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro M N pm pn wide hard
  have m1:1≤(M:ℝ):=by exact_mod_cast pm
  have n1:1≤(N:ℝ):=by exact_mod_cast pn
  have mp:0<(M:ℝ):=zero_lt_one.trans_le m1
  have np:0<(N:ℝ):=zero_lt_one.trans_le n1
  let Z:ℝ:=(M:ℝ)*N
  let t:=Z^η
  let v:ℝ:=(N:ℝ)^(1/(R:ℝ))
  let D:=⌈v⌉₊
  let U:ℝ:=(M:ℝ)+(M:ℝ)^(1-ξ)*(N:ℝ)^(2*ξ-1)
  have zp:0<Z:=mul_pos mp np
  have z1:1≤Z:=one_le_mul_of_one_le_of_one_le m1 n1
  have t1:1≤t:=Real.one_le_rpow z1 ep.le
  have tp:0<t:=zero_lt_one.trans_le t1
  have up:0≤U:=by dsimp [U];positivity
  have mU:(M:ℝ)≤U:=le_add_of_nonneg_right (by positivity)
  obtain ⟨K,kM,step⟩:=S m1 n1 wide hard
  obtain ⟨v1,_,Nv⟩:=cutoff_root (N:ℝ) n1 R Rp
  have vd:v≤D:=Nat.le_ceil v
  have d1:(1:ℝ)≤D:=v1.trans vd
  have Dp:0<D:=by exact_mod_cast d1
  have dv:(D:ℝ)≤2*v:=(Nat.ceil_lt_add_one (by linarith:v≥0)).le.trans (by linarith)
  have zd:(D:ℝ)^5≤32*Z^(5/(R:ℝ)):=by
    have l:=pow_le_pow_left₀ (by positivity) dv 5
    have nZ:(N:ℝ)≤Z:=le_mul_of_one_le_left np.le m1
    have p:(v^5:ℝ)≤Z^(5/(R:ℝ)):=by
      dsimp [v];rw [←Real.rpow_natCast,←Real.rpow_mul np.le]
      have i:(1/(R:ℝ))*(5:ℕ)=5/(R:ℝ):=by push_cast;ring
      rw [i];exact Real.rpow_le_rpow np.le nZ (by positivity)
    nlinarith only [l,p]
  have D5:(D:ℝ)≤(D:ℝ)^5:=by
    simpa using (pow_le_pow_right₀ d1 (by decide : 1≤5))
  let T:=H*t^3
  have T1:1≤T:=one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ t1)
  have ds:0≤(D:ℝ)^5*U:=by positivity
  have base (x:ℝ) (x0:0≤x) (xN:x≤N) (xd:x≤D) : B M x K≤2*Real.exp 1*((D:ℝ)^5*U):=by
    apply (gaussian_trivial mp x0 K).trans
    have xx:x≤(D:ℝ)^5:=xd.trans D5
    have prod:=mul_le_mul mU xx x0 up
    nlinarith only [mul_le_mul_of_nonneg_left prod (by positivity:0≤2*Real.exp 1)]
  have recurrence (x:ℝ) (x0:0≤x) (xN:x≤N) (dx:(D:ℝ)<x) :=step Dp dx xN
  have ind:=finite_column_descent (fun x=>B M x K) d1 T1 ds (by positivity:0≤2*Real.exp 1*((D:ℝ)^5*U))
      base recurrence R (N:ℝ) np.le le_rfl (Nv.trans (pow_le_pow_left₀ (by linarith) vd (R+1)))
  have term : (2*T)^R=(2*H)^R*Z^(3*(R:ℝ)*η):=by
    dsimp [T,t]
    rw [show 2*(H*(Z^η)^3)=(2*H)*(Z^η)^3 by ring,mul_pow]
    congr 1
    rw [←Real.rpow_natCast (Z^η) 3,←Real.rpow_mul zp.le,←Real.rpow_natCast,←Real.rpow_mul zp.le]
    congr 1;push_cast;ring
  have actual:=dyadic_le_gaussian (N:=N) pm (by exact_mod_cast kM)
  have b:=mul_le_mul_of_nonneg_left ind qp.le
  rw [term] at b
  have d:=mul_le_mul_of_nonneg_left zd (by positivity:0≤Q*(2*H)^R*Z^(3*(R:ℝ)*η)*(2*Real.exp 1+1)*U)
  apply actual.trans (b.trans ?_)
  change _≤A*Z^(3*(R:ℝ)*η+5/(R:ℝ))*U
  rw [Real.rpow_add zp];dsimp [A];nlinarith only [d]

theorem anisotropic_of_small_kernel {sector:ℝ→ℝ→ℕ→ℕ→ℝ} {ξ:ℝ} (lo:1<ξ) (hi:ξ≤2) (grow:Growth ξ)
    (gcd:LargeGcdStepFor sector) (kernel:SmallKernelFor sector ξ) : Anisotropic ξ := by
  intro ε ep
  obtain ⟨k,rsmall⟩:=exists_nat_one_div_lt (by positivity:0<ε/10)
  let R:=k+1
  have rp:0<R:=by dsimp [R];omega
  have rp':0<(R:ℝ):=by exact_mod_cast rp
  let η:=ε/(6*(R:ℝ))
  have pos:0<η:=by dsimp [η];positivity
  have five:5/(R:ℝ)≤ε/2:=by
    have r:((R:ℝ))=(k:ℝ)+1:=by simp [R]
    rw [r,show 5/((k:ℝ)+1)=5*(1/((k:ℝ)+1)) by ring];linarith only [rsmall]
  have exp1:3*(R:ℝ)*η+5/(R:ℝ)≤ε:=by
    have eq:3*(R:ℝ)*η=ε/2:=by dsimp [η];field_simp [rp'.ne'];ring
    linarith only [eq,five]
  have exp2:2*η≤ε:=by
    have one:1≤(R:ℝ):=by exact_mod_cast rp
    dsimp [η];rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left one ep.le,ep.le]
  obtain ⟨H,hpos,hard⟩:=frozen_bound lo.le hi pos gcd kernel R rp
  obtain ⟨C,c,g⟩:=grow η pos
  let T:=max 1600 (max (4*C) H)
  have t0:0<T:=lt_of_lt_of_le (by norm_num) (le_max_left ..)
  refine ⟨T,t0,?_⟩
  intro M N pm pn
  let Z:ℝ:=(M:ℝ)*N
  let F:ℝ:=(M:ℝ)^(1-ξ)*(N:ℝ)^(2*ξ-1)
  have m1:(1:ℝ)≤M:=by exact_mod_cast pm
  have n1:(1:ℝ)≤N:=by exact_mod_cast pn
  have mp:0<(M:ℝ):=by positivity
  have np:0<(N:ℝ):=by positivity
  have z1:1≤Z:=one_le_mul_of_one_le_of_one_le m1 n1
  have zp:0<Z:=zero_lt_one.trans_le z1
  have t1:1≤Z^η:=Real.one_le_rpow z1 pos.le
  have f0:0≤F:=by dsimp [F];positivity
  change HeathBrownDyadic.B M N≤T*Z^ε*((M:ℝ)+F)
  by_cases easy:(N:ℝ)^2≤M
  · have h:=initial_operator pm pn
    have cT:(1600:ℝ)≤T:=le_max_left ..
    have c1:(1600:ℝ)≤T*Z^ε:=cT.trans (le_mul_of_one_le_right t0.le (Real.one_le_rpow z1 ep.le))
    exact h.trans ((by linarith:800*((M:ℝ)+(N:ℝ)^2)≤1600*(M:ℝ)).trans (mul_le_mul c1
      (le_add_of_nonneg_right f0) mp.le (by positivity)))
  by_cases hh:4*(N:ℝ)*Z^η≤M
  · apply (hard pm pn (le_of_not_ge easy) hh).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right ..).trans (le_max_right ..))
      (Real.rpow_le_rpow_of_exponent_le z1 exp1) (by positivity) t0.le) (by positivity)
  · have near:=near_diagonal_power mp np t1 lo.le hi (le_of_not_ge hh)
    have h:=g M N pm pn
    have e:=mul_le_mul_of_nonneg_left (add_le_add (le_refl (M:ℝ)) near) (by positivity:0≤C*Z^η)
    have cT:4*C≤T:=(le_max_left ..).trans (le_max_right ..)
    have H:HeathBrownDyadic.B M N ≤4*C*Z^(2*η)*((M:ℝ)+F):=by
      rw [show 2*η=η+η by ring,Real.rpow_add zp]
      apply (h.trans e).trans
      change C*Z^η*((M:ℝ)+4*Z^η*F)≤_
      nlinarith only [mul_le_mul_of_nonneg_left t1 (by positivity:0≤C*Z^η*(M:ℝ)),show 0≤C*Z^η*(M:ℝ) by positivity]
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul cT (Real.rpow_le_rpow_of_exponent_le z1 exp2) (by positivity) t0.le) (by positivity))

end QuadraticLargeSieve.HeathBrownDyadic.Wide
