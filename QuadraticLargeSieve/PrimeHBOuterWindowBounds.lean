import QuadraticLargeSieve.PrimeHBPartitionBlocks
import QuadraticLargeSieve.PrimeHBPhysicalSumGrowth
import QuadraticLargeSieve.PrimeHBAllRowContractions

/-! Uniform comparison of physical windows at either parity scale,
using the energy of the original, uncontracted coefficient vector. -/
noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical
open Separate.Partition Separate.Windows

def slice (N:ℝ) (d:ℕ) (u:Bool):Finset ℕ:=
  Wide.columnSlice (N/d) (sectorCols (Wide.columns N) d) u

theorem twist_energy (s:ℕ) (P:Finset ℕ) (a:ℕ→ℂ):normSq P (twistColumn s a)≤normSq P a:=by
  apply sum_le_sum;intro i _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  rw [twistColumn,norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (Separate.jacobi_norm ..)

theorem base_energies {N:ℝ} {d:ℕ} (dp:0<d) (dn:(d:ℝ)<N) (u:Bool) (a:ℕ→ℂ):
    normSq (slice N d u) (firstCol a d)≤normSq (Wide.columns N) a ∧
    normSq (slice N d u) (lastCol a d)≤normSq (Wide.columns N) a:=by
  have s:=(window_data dp dn u a).2.2.2.2
  exact ⟨s,by simpa only [slice,lastCol,normSq,Complex.norm_conj] using s⟩

set_option maxHeartbeats 1200000 in
/-- Both s=1 and s=2 can use one common row cutoff K. The even rows
are restricted by the particular row set (at most K/2). -/
theorem parity_window_growth {ξ ε:ℝ} (xp:1≤ξ) (grow:Growth ξ) (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀{M N:ℝ} {d K:ℕ},1≤N→N≤M→0<d→(d:ℝ)<N→0<K→(K:ℝ)≤M→
    ∀u v:Bool,∀S⊆oddSquarefree K,∀a p q:ℕ→ℂ,
    normSq (slice N d u) p≤normSq (Wide.columns N) a→
    normSq (slice N d v) q≤normSq (Wide.columns N) a→
    ∀{T:ℝ},0<T→T≤2*M→∀{g e:ℕ},0<g→0<e→
    let U:ℝ:=(K:ℝ)^(ξ-1/2)
    let E:=normSq (Wide.columns N) a
    ‖contraction (slice N d u) (slice N d v) S p q (fun _ _ b=>directArgument T g b)‖
      ≤ C*(M*N)^ε*(N+√M*U)*E ∧
    (T/e)*‖contraction (slice N d u) (slice N d v) S (halfColumn p) (halfColumn q) (dualArgument T e)‖
      ≤ C*(M*N)^ε*(M+√M*U)*E:=by
  obtain ⟨A,ap,bound⟩:=Data.physical_sum_growth xp grow ep
  refine ⟨2*A*2^ε,by positivity,?_⟩
  intro M N d K n1 nm dp dn kp km u v S hs a p q pl ql T tp tm g e gp epos
  let n:=Wide.integerScale (N/d) u
  let m:=Wide.integerScale (N/d) v
  let P:=slice N d u
  let Q:=slice N d v
  obtain ⟨np,ln,un,ps,_⟩:=window_data dp dn u a
  obtain ⟨mp,lm,um,qs,_⟩:=window_data dp dn v a
  let s:=Data.ofBlocks hs ps qs np mp
  have cover:∀i∈s.P,∀j∈s.Q,(i*j).divisors⊆s.D:=fun _ hi _ hj=>covers_products ps qs hi hj
  let X:=N/(d:ℝ)/2
  have x0:0<X:=by dsimp [X];have :0<N:=zero_lt_one.trans_le n1;positivity
  have h:=bound s kp cover p q T X g e tp x0 gp epos ln lm (by dsimp [s,X,Data.ofBlocks];linarith only [un])
    (by dsimp [s,X,Data.ofBlocks];linarith only [um])
  let U:ℝ:=(K:ℝ)^(ξ-1/2)
  let E:=normSq (Wide.columns N) a
  let Z:ℝ:=(K:ℝ)*max (n:ℝ) m
  have n0:0≤N:=zero_le_one.trans n1
  have M0:0≤M:=n0.trans nm
  have d1:1≤(d:ℝ):=by exact_mod_cast dp
  have e1:1≤(e:ℝ):=by exact_mod_cast epos
  have sub:N/(d:ℝ)≤N:=div_le_self n0 d1
  have xx:X≤N:=by dsimp [X];linarith
  have factor:(Z:ℝ)^ε≤2^ε*(M*N)^ε:=by
    rw [←Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (mul_nonneg M0 n0)]
    have h:max (n:ℝ) m≤2*N:=max_le (by dsimp [n];linarith only [un,sub]) (by dsimp [m];linarith only [um,sub])
    exact Real.rpow_le_rpow (by dsimp [Z];positivity) ((mul_le_mul km h (by positivity) M0).trans_eq (by ring)) ep.le
  have en:√(normSq P p)*√(normSq Q q)≤E:=by
    unfold E
    rw [←Real.sq_sqrt (energy_nonneg (Wide.columns N) a),sq]
    exact mul_le_mul (Real.sqrt_le_sqrt pl) (Real.sqrt_le_sqrt ql) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have rt:√T≤2*√M:=by
    rw [←Real.sqrt_sq (show 0≤2*√M by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt M0];linarith
  have te:T/(e:ℝ)≤T:=div_le_self tp.le e1
  have unon:0≤U:=by dsimp [U];positivity
  have direct:√T*U+X≤2*(N+√M*U):=by nlinarith only [mul_le_mul_of_nonneg_right rt unon,xx,n0]
  have dual:√(T/(e:ℝ))*U+T/e≤2*(M+√M*U):=by
    nlinarith only [mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt te).trans rt) unon,te,tm]
  have up (v w:ℝ) (nn:0≤v) (vw:v≤2*w) :
      A*Z^ε*v*(√(normSq P p)*√(normSq Q q))≤(2*A*2^ε)*(M*N)^ε*w*E:=by
    have wn:0≤w:=by linarith only [vw,nn]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left factor ap.le) vw nn (by positivity)) en
      (by positivity) (by positivity)).trans_eq (by ring)
  exact ⟨h.1.trans (up _ _ (by positivity) direct),h.2.trans (up _ _ (by positivity) dual)⟩

end QuadraticLargeSieve.HeathBrownDyadic.Physical
