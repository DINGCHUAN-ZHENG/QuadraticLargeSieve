import QuadraticLargeSieve.PrimeHBRealColumnWindows
import QuadraticLargeSieve.PrimeHBSectorAssembly

/-! The two integral column intervals and the tail error refer to the
actual cofactor columns obtained from the fixed gcd of the Gaussian form. -/
noncomputable section
open Finset Real
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical

theorem cofactor_columns {N:ℝ} {d:ℕ} (dp:0<d) (dN:(d:ℝ)<N):
    sectorCols (Wide.columns N) d⊆Wide.columns (N/d) := by
  intro i hi
  have e:=(columns_inputs dp dN hi)
  have pd:0<(d:ℝ):=by exact_mod_cast dp
  have nn:0≤N:=pd.le.trans dN.le
  obtain ⟨⟨lower,upper⟩,_,_⟩:=(Wide.mem_columns nn).mp e.2.2.2.2
  push_cast at lower upper
  apply (Wide.mem_columns (div_nonneg nn pd.le)).mpr
  refine ⟨⟨(div_lt_iff₀ pd).mpr (by linarith only [lower]),?_⟩,e.2.1,e.2.2.1⟩
  rw [←mul_div_assoc];apply (le_div_iff₀ pd).mpr;linarith only [upper]

theorem cofactor_energy {S:Finset ℕ} {d:ℕ} (dp:0<d) (a:ℕ→ℂ):
    normSq (sectorCols S d) (fun i=>a (d*i)) ≤normSq S a := by
  let P:=sectorCols S d
  have inject:Set.InjOn (fun i:ℕ=>d*i) P:=fun _ _ _ _ eq=>Nat.eq_of_mul_eq_mul_left dp eq
  have h:(P.image (fun i:ℕ=>d*i))⊆S:=by
    intro i hi;obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
    exact (mem_sectorCols dp).mp hj
  have e:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>‖a i‖^2) h (fun _ _ _=>sq_nonneg _)
  rw [Finset.sum_image inject] at e
  exact e

theorem cofactor_card {S:Finset ℕ} {d:ℕ} (dp:0<d) : (sectorCols S d).card≤S.card := by
  apply Finset.card_le_card_of_injOn (fun i=>d*i)
  · exact fun _ hi=>(mem_sectorCols dp).mp hi
  · exact fun _ _ _ _ eq=>Nat.eq_of_mul_eq_mul_left dp eq

def windowForm (P Q:Finset ℕ) (d:ℕ) (a:ℕ→ℂ) (f:ℕ→ℝ) : ℝ :=
  ∑i∈P,∑j∈Q,if i.Coprime j then Wide.scalar (d*i) (d*j) a*f (i*j) else 0

theorem four_windows (N:ℝ) (d:ℕ) (a:ℕ→ℂ) (f:ℕ→ℝ) :
    let S:=sectorCols (Wide.columns N) d
    let split:=Wide.columnSlice (N/d) S
    form (Wide.columns N) d a f = ∑u:Bool,∑v:Bool,windowForm (split u) (split v) d a f := by
  exact Wide.slice_pair .. 

theorem window_data {N:ℝ} {d:ℕ} (dp:0<d) (dn:(d:ℝ)<N) (u:Bool) (a:ℕ→ℂ):
    let H:=N/d
    let P:=Wide.columnSlice H (sectorCols (Wide.columns N) d) u
    let n:=Wide.integerScale H u
    0<n ∧ H/2≤n ∧ (n:ℝ)≤2*H ∧ P⊆block n ∧
    normSq P (fun i=>a (d*i))≤normSq (Wide.columns N) a := by
  have pd:0<(d:ℝ):=by exact_mod_cast dp
  have h1:1≤N/(d:ℝ):=(one_le_div pd).mpr dn.le
  obtain ⟨yp,l,h⟩:=Wide.scale_range h1 u
  refine ⟨yp,l,h,Wide.slice_in h1 (cofactor_columns dp dn) u,?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>sq_nonneg _)).trans (cofactor_energy dp a)

private theorem abs_scalar (i j:ℕ) (a:ℕ→ℂ):|Wide.scalar i j a|≤‖a i‖*‖a j‖ := by
  simpa only [Wide.scalar,norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (a i*starRingEnd ℂ (a j))

theorem discarded_form {η:ℝ} (ep:0<η) : ∃C:ℝ,0≤C ∧ ∀{M N:ℝ} {d K:ℕ},1≤N→N≤M→
    0<d→(d:ℝ)<N→N^2/M*(M*N)^η<K→∀a:ℕ→ℂ,
    |form (Wide.columns N) d a (fun Q=>PrimitiveRows.discarded d Q M K)|≤C*normSq (Wide.columns N) a := by
  obtain ⟨C,c,err⟩:=PrimitiveRows.discarded_small ep
  refine ⟨2*C,by positivity,?_⟩
  intro M N d K n1 nm dp dn low a
  let P:=sectorCols (Wide.columns N) d
  let f (i:ℕ):=‖a (d*i)‖
  let R:=C/(M*N)
  have np:0<N:=zero_lt_one.trans_le n1
  have mp:0<M:=np.trans_le nm
  have cp:0≤R:=by dsimp [R];positivity
  have small (i:ℕ) (ih:i∈P) (j:ℕ) (jh:j∈P): |PrimitiveRows.discarded d (i*j) M K|≤R:=by
    have hi:=(Wide.mem_columns np.le).mp ((mem_sectorCols dp).mp ih)
    have hj:=(Wide.mem_columns np.le).mp ((mem_sectorCols dp).mp jh)
    have ni:= (columns_inputs dp dn ih).1
    have nj:= (columns_inputs dp dn jh).1
    have bound:=mul_le_mul hi.1.2 hj.1.2 (Nat.cast_nonneg _) (by positivity)
    push_cast at bound
    apply err n1 nm dp dn.le (Nat.mul_pos (by omega) (by omega)) _ low
    push_cast; nlinarith only [bound]
  have sumBound:|form (Wide.columns N) d a (fun Q=>PrimitiveRows.discarded d Q M K)|≤R*(∑i∈P,f i)^2:=by
    let term (i j:ℕ):ℝ:=if i.Coprime j then Wide.scalar (d*i) (d*j) a*PrimitiveRows.discarded d (i*j) M K else 0
    change |∑i∈P,∑j∈P,term i j|≤_
    calc _ ≤ ∑i∈P,∑j∈P,|term i j| := (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs ..))
         _ ≤ ∑i∈P,∑j∈P,R*(f i*f j) := by
           apply sum_le_sum;intro i ih;apply sum_le_sum;intro j jh
           by_cases pos:i.Coprime j
           · simp only [term,if_pos pos,abs_mul];rw [mul_comm R]
             exact mul_le_mul (abs_scalar _ _ a) (small i ih j jh) (abs_nonneg _) (by dsimp [f];positivity)
           · simp only [term,if_neg pos,abs_zero]; dsimp [f];positivity
         _ = _ := by simp only [←mul_sum,sq,sum_mul]
  have card:(P.card:ℝ)≤2*N:=(by exact_mod_cast cofactor_card (S:=Wide.columns N) dp: (P.card:ℝ)≤(Wide.columns N).card).trans (Wide.column_count np.le)
  have cs: (∑i∈P,f i)^2≤(P.card:ℝ)*normSq (Wide.columns N) a:=(Wide.cs P (fun i=>a (d*i))).trans
    (mul_le_mul_of_nonneg_left (cofactor_energy dp a) (Nat.cast_nonneg _))
  have energy:0≤normSq (Wide.columns N) a:=sum_nonneg (fun _ _=>sq_nonneg _)
  have rr:R*(2*N)≤2*C:=by
    dsimp [R]
    calc _=(2*C)/M:=by field_simp
         _≤_:=div_le_self (by positivity) (n1.trans nm)
  apply sumBound.trans
  calc _≤R*((2*N)*normSq (Wide.columns N) a):=mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right card energy)) cp
       _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right rr energy

end QuadraticLargeSieve.HeathBrownDyadic.Physical
