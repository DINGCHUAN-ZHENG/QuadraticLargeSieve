import QuadraticLargeSieve.PrimeHBLargeGCDCofactor
import QuadraticLargeSieve.PrimeHeathBrownAmplification
import QuadraticLargeSieve.PrimeHBWideComparison

/-! The real cofactor interval (H,2H] may cross the endpoint of an
integer dyadic interval. Split it into disjoint lower and upper pieces
with the actual integer scales floor H and ceil H. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def integerScale (H:ℝ) (upper:Bool):ℕ := if upper then ⌈H⌉₊ else ⌊H⌋₊

def columnSlice (H:ℝ) (S:Finset ℕ) (upper:Bool) : Finset ℕ :=
  S.filter (fun n=>if upper then 2*⌊H⌋₊<n else n≤2*⌊H⌋₊)

theorem scale_range {H:ℝ} (h1:1≤H) (upper:Bool) :
    0 < integerScale H upper ∧ H/2≤(integerScale H upper:ℝ) ∧ (integerScale H upper:ℝ)≤2*H := by
  have f:1≤⌊H⌋₊:= (Nat.le_floor_iff (by linarith)).mpr (by simpa using h1)
  have f1:(1:ℝ)≤⌊H⌋₊:=by exact_mod_cast f
  have upper' := Nat.lt_floor_add_one H
  have low:=Nat.floor_le (by linarith:0≤H)
  have ceil:=Nat.le_ceil H
  have ceil' := Nat.ceil_lt_add_one (by linarith:0≤H)
  cases upper <;> simp only [integerScale,if_true,if_false,Bool.false_eq_true]
  · exact ⟨by omega,by linarith,by linarith⟩
  · refine ⟨Nat.pos_of_ne_zero (fun z=>?_),(by linarith),(by linarith)⟩
    rw [z,Nat.cast_zero] at ceil;linarith

theorem slice_in {H:ℝ} (one:1≤H) {S:Finset ℕ} (s:S⊆columns H) (u:Bool) :
    columnSlice H S u ⊆block (integerScale H u) := by
  intro i hi
  obtain ⟨is,h⟩:=mem_filter.mp hi
  obtain ⟨⟨il,iu⟩,iod,isq⟩:=(mem_columns (by linarith)).mp (s is)
  apply block_mem_exact.mpr
  have f:1≤⌊H⌋₊:= (Nat.le_floor_iff (by linarith)).mpr (by simpa using one)
  have fH:=Nat.floor_le (by linarith:0≤H)
  have cH:=Nat.le_ceil H
  cases u <;> simp only [integerScale,Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact ⟨by exact_mod_cast fH.trans_lt il,h,iod,isq⟩
  · have cut:⌈H⌉₊≤2*⌊H⌋₊:=(Nat.ceil_le_floor_add_one H).trans (by omega)
    exact ⟨cut.trans_lt h,by exact_mod_cast (show (i:ℝ)≤2*⌈H⌉₊ by linarith),iod,isq⟩

theorem slice_partition {G:Type*} [AddCommMonoid G] (H:ℝ) (S:Finset ℕ) (F:ℕ→G) :
    (∑i∈S,F i)=∑u:Bool,∑i∈columnSlice H S u,F i := by
  rw [Fintype.sum_bool]
  simp only [columnSlice,if_true,if_false,Bool.false_eq_true]
  conv_rhs => rhs;rw [show S.filter (fun n=>n≤2*⌊H⌋₊)=S.filter (fun n=>¬2*⌊H⌋₊<n) by ext n;simp]
  exact (Finset.sum_filter_add_sum_filter_not S (fun n:ℕ=>2*⌊H⌋₊<n) F).symm

theorem slice_pair {G:Type*} [AddCommMonoid G] (H:ℝ) (S T:Finset ℕ) (F:ℕ→ℕ→G) :
    (∑i∈S,∑j∈T,F i j) = ∑u:Bool,∑v:Bool,∑i∈columnSlice H S u,∑j∈columnSlice H T v,F i j := by
  rw [slice_partition H S]
  apply sum_congr rfl;intro u _
  simp_rw [slice_partition H T]
  rw [Finset.sum_comm]

theorem slice_energy {N:ℝ} (nn:0≤N) {d:ℕ} (dp:0<d) (a:ℕ→ℂ) :
    (∑u:Bool,normSq (columnSlice (N/d) (columns (N/d)) u) (coeff N d a)) ≤normSq (columns N) a := by
  rw [show (∑u:Bool,normSq (columnSlice (N/d) (columns (N/d)) u) (coeff N d a))=
      normSq (columns (N/d)) (coeff N d a) from (slice_partition (N/d) _ _).symm]
  rw [cofactor_energy nn dp]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>sq_nonneg _)

end QuadraticLargeSieve.HeathBrownDyadic.Wide
