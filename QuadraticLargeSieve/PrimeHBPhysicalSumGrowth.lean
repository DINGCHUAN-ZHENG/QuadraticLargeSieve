import QuadraticLargeSieve.PrimeHBPhysicalShellGrowth
import QuadraticLargeSieve.PrimeHBPhysicalContractions

noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition

theorem floor_scale_bound {B i:ℕ} (bp:0<B) (h:i<count B) : floorScale i≤B:=by
  cases i with
  | zero => exact bp
  | succ j =>
    dsimp [count] at h
    change 2^j≤B
    exact (Nat.pow_le_pow_right (by decide) (by omega:j≤Nat.log 2 B)).trans (Nat.pow_log_le_self 2 bp.ne')

private theorem count_three {η:ℝ} (hp:0<η) :
    ∃C:ℝ,0<C ∧ ∀(B N L:ℕ),0<B→0<N→0<L→
      (count B:ℝ)*count (2*N)*count (2*L)≤C*((B:ℝ)*max (N:ℝ) L)^η := by
  let δ:=η/3
  have dp:0<δ:=by dsimp [δ];positivity
  obtain ⟨A,ap,f⟩:=count_bound δ dp
  refine ⟨(A*2^δ)^3,by positivity,?_⟩
  intro B N L bp np lp
  let Z:ℝ:=(B:ℝ)*max (N:ℝ) L
  have b1:1≤(B:ℝ):=by exact_mod_cast bp
  have n1:1≤(N:ℝ):=by exact_mod_cast np
  have h1:1≤max (N:ℝ) L:=n1.trans (le_max_left ..)
  have z1:1≤Z:=one_le_mul_of_one_le_of_one_le b1 h1
  have zp:0<Z:=zero_lt_one.trans_le z1
  have bz:(B:ℝ)≤Z:=le_mul_of_one_le_right (Nat.cast_nonneg B) h1
  have mz:max (N:ℝ) L≤Z:=le_mul_of_one_le_left (zero_le_one.trans h1) b1
  have each (X:ℕ) (p:0<X) (bound:(X:ℝ)≤2*Z): (count X:ℝ)≤(A*2^δ)*Z^δ:=by
    calc _≤A*(X:ℝ)^δ:=f X p
         _≤A*(2*Z)^δ:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) bound dp.le) ap.le
         _=_:=by rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) zp.le];ring
  have b:=each B bp (by linarith)
  have n:=each (2*N) (by omega) (by push_cast;linarith only [(le_max_left (N:ℝ) L).trans mz])
  have l:=each (2*L) (by omega) (by push_cast;linarith only [(le_max_right (N:ℝ) L).trans mz])
  have h:=mul_le_mul (mul_le_mul b n (Nat.cast_nonneg _) (by positivity)) l (Nat.cast_nonneg _) (by positivity)
  have t:(Z^δ)^3=Z^η:=by rw [←Real.rpow_natCast,←Real.rpow_mul zp.le];congr 1;dsimp [δ];push_cast;ring
  apply h.trans_eq;rw [←t];ring

theorem Data.physical_sum_growth {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀(s:Data),0<s.B → (∀n∈s.P,∀m∈s.Q,(n*m).divisors⊆s.D) →
      ∀(a c:ℕ→ℂ)(M X:ℝ)(g e:ℕ),0<M→0<X→0<g→0<e→
      X≤s.N→X≤s.L→(s.N:ℝ)≤4*X→(s.L:ℝ)≤4*X →
      let U:ℝ:=(s.B:ℝ)^(ξ-1/2)
      let Z:ℝ:=(s.B:ℝ)*max (s.N:ℝ) s.L
      let E:=√(normSq s.P a)*√(normSq s.Q c)
      ‖s.kernelContraction a c (fun _ _ b=>(g:ℝ)*√(b/M))‖≤ C*Z^ε*(√M*U+X)*E ∧
      (M/e)*‖s.kernelContraction (Windows.halfColumn a) (Windows.halfColumn c)
        (fun n m b=>√((b:ℝ)*M/(e*n*m)))‖≤C*Z^ε*(√(M/e)*U+M/e)*E := by
  let η:=ε/2
  have pos:0<η:=by dsimp [η];positivity
  obtain ⟨A,ap,bnd⟩:=Windows.smoothed_growth xp grow pos
  obtain ⟨D,dp,cnt⟩:=count_three pos
  refine ⟨D*A,by positivity,?_⟩
  intro s bp cover a c M X g e mp xp' gp ep xn xl nx lx
  let Z:ℝ:=(s.B:ℝ)*max (s.N:ℝ) s.L
  let E:=√(normSq s.P a)*√(normSq s.Q c)
  let U:ℝ:=(s.B:ℝ)^(ξ-1/2)
  have mp':0<M/(e:ℝ):=by positivity
  have en:0≤E:=by dsimp [E];positivity
  have u0:0≤U:=by dsimp [U];positivity
  have zp:0<Z:=mul_pos (by exact_mod_cast bp) ((by exact_mod_cast s.np:0<(s.N:ℝ)).trans_le (le_max_left ..))
  have eta:0≤ξ-1/2:=by linarith
  let indexed (i j k:ℕ):=s.window i j k
  have point (i j k:ℕ) (ib:i∈range (count s.B)) := bnd (indexed i j k) bucket_card bucket_card a c M X g e mp xp' gp ep xn xl nx lx
  have mono (i:ℕ) (ib:i∈range (count s.B)) (P R:ℝ) (p0:0≤P) (r0:0≤R):
      A*((floorScale i:ℝ)*max (s.N:ℝ) s.L)^η*(P*(floorScale i:ℝ)^(ξ-1/2)+R)*E≤
        A*Z^η*(P*U+R)*E:=by
    have b:(floorScale i:ℝ)≤s.B:=by exact_mod_cast floor_scale_bound bp (mem_range.mp ib)
    have f:=Real.rpow_le_rpow (by positivity:0≤(floorScale i:ℝ)) b eta
    have z:=Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right b (by positivity:0≤max (s.N:ℝ) s.L)) pos.le
    apply mul_le_mul_of_nonneg_right _ en
    exact mul_le_mul (mul_le_mul_of_nonneg_left z ap.le) (add_le_add_left (mul_le_mul_of_nonneg_left f p0) R) (by positivity) (by positivity)
  have collect (F:ℕ→ℕ→ℕ→ℝ) (P R:ℝ) (p0:0≤P) (r0:0≤R)
      (h:∀i∈range (count s.B),∀j∈range (count (2*s.N)),∀k∈range (count (2*s.L)),F i j k≤A*Z^η*(P*U+R)*E):
      (∑i∈range (count s.B),∑j∈range (count (2*s.N)),∑k∈range (count (2*s.L)),F i j k) ≤ (D*A)*Z^ε*(P*U+R)*E := by
    have c:=sum_le_sum (fun i hi=>sum_le_sum (fun j hj=>sum_le_sum (fun k hk=>h i hi j hj k hk)))
    simp only [sum_const,card_range,nsmul_eq_mul] at c
    have t:=mul_le_mul_of_nonneg_right (cnt s.B s.N s.L bp s.np s.lp) (by positivity:0≤A*Z^η*(P*U+R)*E)
    have eq:Z^η*Z^η=Z^ε:=by rw [←Real.rpow_add zp];congr 1;dsimp [η];ring
    apply c.trans;rw [←eq]
    change (count s.B:ℝ)*count (2*s.N)*count (2*s.L)*(A*Z^η*(P*U+R)*E)≤D*Z^η*(A*Z^η*(P*U+R)*E) at t
    convert t using 1 <;> ring
  constructor
  · rw [s.direct_kernel_eq a c mp gp]
    apply (s.full_shell_bound cover ..).trans
    apply collect _ _ _ (Real.sqrt_nonneg _) xp'.le
    intro i hi j hj k hk
    exact (point i j k hi).1.trans (mono i hi _ _ (Real.sqrt_nonneg _) xp'.le)
  · rw [s.reciprocal_kernel_eq a c mp ep]
    apply (mul_le_mul_of_nonneg_left (s.full_shell_bound cover ..) mp'.le).trans
    simp_rw [Finset.mul_sum]
    apply collect _ _ _ (Real.sqrt_nonneg _) mp'.le
    intro i hi j hj k hk
    exact (point i j k hi).2.trans (mono i hi _ _ (Real.sqrt_nonneg _) mp'.le)

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition
