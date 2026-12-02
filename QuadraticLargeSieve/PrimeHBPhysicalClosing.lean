import QuadraticLargeSieve.PrimeHBPhysicalSumGrowth
import QuadraticLargeSieve.PrimeHBLeadingEstimate
import QuadraticLargeSieve.PrimeHBSmallKernelReduction

/-! The sector of the genuine Gaussian form is a sum of four terms.
The leading cancellation and discarded high-core term are proved results.
This file combines them with the two physical low-core error estimates. -/
noncomputable section
open Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical

def ErrorEstimates (ξ ε:ℝ) : Prop := ∃C:ℝ,0<C ∧ ∀{M N:ℝ} {d K:ℕ},
    1≤N→N≤M→0<d→(d:ℝ)<N→0<K→(K:ℝ)≤M→∀a:ℕ→ℂ,
    |form (Wide.columns N) d a (fun q=>PrimitiveRows.dualError d q M K)| ≤
      C*(M*N)^ε*(d:ℝ)*(M+√M*(K:ℝ)^(ξ-1/2))*normSq (Wide.columns N) a ∧
    |form (Wide.columns N) d a (fun q=>PrimitiveRows.directError d q M K)| ≤
      C*(M*N)^ε*(d:ℝ)*(N+√M*(K:ℝ)^(ξ-1/2))*normSq (Wide.columns N) a

theorem close_sector {ξ:ℝ} (one:1≤ξ) (two:ξ≤2) (grow:Growth ξ)
    (errors:∀ε:ℝ,0<ε→ErrorEstimates ξ ε):Wide.SmallKernelFor Wide.Csame ξ := by
  intro ε ep
  obtain ⟨A,ap,main⟩:=Leading.main_sector one two grow ep
  obtain ⟨G,gp,both⟩:=errors ε ep
  obtain ⟨C,cn,trunc⟩:=discarded_form ep
  refine ⟨A+2*G+C,by positivity,?_⟩
  intro M N K d n1 nm d1 dx kl kh
  have np:0<N:=zero_lt_one.trans_le n1
  have mp:0<M:=np.trans_le nm
  have dp:0<d:=d1
  have di:1≤(d:ℝ):=by exact_mod_cast d1
  let t:ℝ:=(M*N)^ε
  have t1:1≤t:=Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (n1.trans nm) n1) ep.le
  have t0:0<t:=zero_lt_one.trans_le t1
  have kp:0<K:=by
    have h:(0:ℝ)<K:=lt_trans (by positivity) kl
    exact_mod_cast h
  have kM:(K:ℝ)≤M:=kh.trans (div_le_self mp.le t1)
  let U:ℝ:=√M*(K:ℝ)^(ξ-1/2)
  let V:ℝ:=√M*N/√(K:ℝ)
  let E:= M+N+U+V
  have u0:0≤U:=by dsimp [U];positivity
  have v0:0≤V:=by dsimp [V];positivity
  have d4:(d:ℝ)≤(d:ℝ)^4:=by simpa using pow_le_pow_right₀ di (by decide:1≤4)
  have E1:1≤E:=by dsimp [E];linarith
  have mainE:U+V≤E:=by dsimp [E];linarith
  have dualE:M+U≤E:=by dsimp [E];linarith
  have directE:N+U≤E:=by dsimp [E];linarith
  have loss:1≤(d:ℝ)^4*t*E:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ di) t1) E1
  apply Wide.Csame_le (by positivity)
  intro a mono
  let energy:=normSq (Wide.columns N) a
  have nn:0≤energy:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let R:= (d:ℝ)^4*t*E*energy
  have convert_error (x:ℝ) (x0:0≤x) (xe:x≤E) :
     G*t*(d:ℝ)*x*energy≤G*R:=by
    have growth:=mul_le_mul d4 xe x0 (pow_nonneg (Nat.cast_nonneg d) 4)
    have h:=mul_le_mul_of_nonneg_right growth (by positivity:0≤G*t*energy)
    dsimp [R];nlinarith only [h]
  let F:=form (Wide.columns N) d a
  have m: F (fun q=>PrimitiveRows.pairMain d q M K)≤A*R:=by
    apply (le_abs_self _).trans ( (main n1 nm dp dx kp kM a).trans ?_)
    have h:=mul_le_mul_of_nonneg_right mainE (by positivity:0≤A*(d:ℝ)^4*t*energy)
    change A*(d:ℝ)^4*t*(U+V)*energy≤A*((d:ℝ)^4*t*E*energy)
    nlinarith only [h]
  obtain ⟨ub,vb⟩:=both n1 nm dp dx kp kM a
  have du: F (fun q=>PrimitiveRows.dualError d q M K)≤G*R:=
    (le_abs_self _).trans (ub.trans (convert_error (M+U) (by positivity) dualE))
  have dr: -F (fun q=>PrimitiveRows.directError d q M K)≤G*R:=
    (neg_le_abs _).trans (vb.trans (convert_error (N+U) (by positivity) directE))
  have tail: F (fun q=>PrimitiveRows.discarded d q M K)≤C*R:=by
    apply (le_abs_self _).trans ( (trunc n1 nm dp dx kl a).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left nn loss) cn
  have split:=sector_decomposition dp dx mp K a mono
  change Wide.pairForm M K (Wide.columns N) d a=F _+F _-F _+F _ at split
  rw [split]
  calc _≤(A+2*G+C)*R := by linarith only [m,du,dr,tail]
       _=_:=by dsimp only [R,energy,E,U,V,t];ring

theorem rectangular_of_actual_errors (errors:∀ξ:ℝ,1<ξ→ξ≤2→Growth ξ→∀ε:ℝ,0<ε→ErrorEstimates ξ ε) :
    HeathBrown := Wide.rectangular_of_same (fun ξ lo hi grow=>close_sector lo.le hi grow (errors ξ lo hi grow))
end QuadraticLargeSieve.HeathBrownDyadic.Physical
