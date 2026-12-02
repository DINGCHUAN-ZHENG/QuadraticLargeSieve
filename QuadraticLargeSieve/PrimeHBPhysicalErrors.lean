import QuadraticLargeSieve.PrimeHBOuterWindowBounds
import QuadraticLargeSieve.PrimeHBOuterFactors
import QuadraticLargeSieve.PrimeHBOddContractions
import QuadraticLargeSieve.PrimeHBEvenSector
import QuadraticLargeSieve.PrimeHBPhysicalClosing

/-! Both error forms of the genuine positive-squarefree Poisson identity,
including the even squarefree rows and all outside ramified divisors. -/
noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical
open PrimitiveRows Separate.Windows

private theorem reduced_rows (K:ℕ):oddSquarefree (K/2)⊆oddSquarefree K:=by
  intro b h
  obtain ⟨p,le,o,s⟩:=metadata h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,le.trans (Nat.div_le_self ..)⟩,o,s⟩

private theorem slice_primitive {N:ℝ} {d:ℕ} (dp:0<d) (dn:(d:ℝ)<N) (u:Bool):
    ∀i∈slice N d u,i≠0 ∧ d.Coprime i:=by
  intro i hi
  have h:=columns_inputs dp dn (mem_filter.mp hi).1
  exact ⟨by omega,h.2.2.2.1⟩

set_option maxHeartbeats 1600000 in
theorem actual_errors {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε): ErrorEstimates ξ ε:=by
  obtain ⟨C,cp,bound⟩:=parity_window_growth xp grow ep
  refine ⟨8*C,by positivity,?_⟩
  intro M N d K n1 nm dp dn kp km a
  have np:0<N:=zero_lt_one.trans_le n1
  have mp:0<M:=np.trans_le nm
  have base:=bound n1 nm dp dn kp km
  let U:ℝ:=(K:ℝ)^(ξ-1/2)
  let E:=normSq (Wide.columns N) a
  have un:0≤U:=by dsimp [U];positivity
  have en:0≤E:=energy_nonneg .. 
  let D:=C*(M*N)^ε*(M+√M*U)*E
  let P:=C*(M*N)^ε*(N+√M*U)*E
  have nD:0≤D:=by dsimp [D];positivity
  have nP:0≤P:=by dsimp [P];positivity
  have two:M≤2*M:=by linarith
  have dual (u v:Bool):|windowForm (slice N d u) (slice N d v) d a (fun q=>dualError d q M K)|≤2*d*D:=by
    have le:= (base_energies dp dn u a).1
    have re:= (base_energies dp dn v a).2
    rw [dual_odd_window mp K _ _ _ (fun i h=>(slice_primitive dp dn u i h).1) (fun j h=>(slice_primitive dp dn v j h).1)]
    apply divisor_pair_norm d _ _ _ (fun e=>M/e) nD (fun e _=>by positivity)
      (fun e h=>mobius_scale_norm mp.le (Nat.pos_of_mem_divisors h))
    · intro e he
      exact (base u v _ (Subset.rfl) a _ _ ((twist_energy e _ _).trans le)
        ((twist_energy e _ _).trans re) mp two (g:=1) (by decide) (Nat.pos_of_mem_divisors he)).2
    · intro e he
      have h:=(base u v _ (reduced_rows K) a _ _ ((twist_energy 2 _ _).trans ((twist_energy e _ _).trans le))
        ((twist_energy 2 _ _).trans ((twist_energy e _ _).trans re)) (T:=2*M) (by positivity)
        le_rfl (g:=1) (by decide) (Nat.pos_of_mem_divisors he)).2
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right two (Nat.cast_nonneg e)) (norm_nonneg _)).trans h
  have direct (od:Odd d) (u v:Bool):|windowForm (slice N d u) (slice N d v) d a (fun q=>directError d q M K)|≤2*d*P:=by
    have le:= (base_energies dp dn u a).1
    have re:= (base_energies dp dn v a).2
    rw [direct_odd_window dp.ne' od M K _ _ _ (slice_primitive dp dn u) (slice_primitive dp dn v)]
    apply divisor_pair_norm d _ _ _ (fun _=>1) nP (fun _ _=>zero_le_one) (fun g _=>Separate.mobius_norm g)
    · intro g hg;rw [one_mul]
      exact (base u v _ (filter_subset ..) a _ _ le re mp two (Nat.pos_of_mem_divisors hg) (e:=1) (by decide)).1
    · intro g hg;rw [one_mul]
      exact (base u v _ ((filter_subset ..).trans (reduced_rows K)) a _ _ ((twist_energy 2 _ _).trans le)
        ((twist_energy 2 _ _).trans re) (T:=M/2) (by positivity) (by linarith)
        (Nat.pos_of_mem_divisors hg) (e:=1) (by decide)).1
  constructor
  · exact (four_window_abs N d a _ dual).trans_eq (by dsimp [D,E,U];ring)
  · rcases Nat.even_or_odd d with even|odd
    · rw [even_form N dp even,abs_zero];positivity
    · exact (four_window_abs N d a _ (direct odd)).trans_eq (by dsimp [P,E,U];ring)

end QuadraticLargeSieve.HeathBrownDyadic.Physical
