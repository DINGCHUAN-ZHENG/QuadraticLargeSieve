import QuadraticLargeSieve.PrimeHBSectorAssembly

/-! Empty exact-gcd sectors of the true odd squarefree column matrix. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical

theorem sector_divisor {x:ℝ} {d i:ℕ} (dp:0<d) (h:i∈sectorCols (Wide.columns x) d):
    Odd d ∧ Squarefree d := by
  have b: d*i∈oddSquarefree ⌊2*x⌋₊ :=(mem_filter.mp ((mem_sectorCols dp).mp h)).1
  obtain ⟨_,_,o,s⟩:=metadata b
  exact ⟨(Nat.odd_mul.mp o).1,s.of_mul_left⟩

theorem even_sector_empty (x:ℝ) {d:ℕ} (dp:0<d) (ev:Even d):
    sectorCols (Wide.columns x) d=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi
  exact (Nat.not_even_iff_odd.mpr (sector_divisor dp hi).1) ev

theorem nonsquarefree_sector_empty (x:ℝ) {d:ℕ} (dp:0<d) (bad:¬Squarefree d):
    sectorCols (Wide.columns x) d=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi;exact bad (sector_divisor dp hi).2

theorem even_form (x:ℝ) {d:ℕ} (dp:0<d) (ev:Even d) (a:ℕ→ℂ) (F:ℕ→ℝ):
    form (Wide.columns x) d a F=0 := by simp [form,even_sector_empty x dp ev]

theorem nonsquarefree_form (x:ℝ) {d:ℕ} (dp:0<d) (bad:¬Squarefree d) (a:ℕ→ℂ) (F:ℕ→ℝ):
    form (Wide.columns x) d a F=0 := by simp [form,nonsquarefree_sector_empty x dp bad]

theorem pairForm_of_empty (M x:ℝ) (K:ℕ) {d:ℕ} (dp:0<d) (empty:sectorCols (Wide.columns x) d=∅) (a:ℕ→ℂ):
    Wide.pairForm M K (Wide.columns x) d a=0 := by
  simp only [Wide.pairForm,sector_sum _ dp,empty,sum_empty,mul_zero,tsum_zero]

theorem even_pairForm (M x:ℝ) (K:ℕ) {d:ℕ} (dp:0<d) (ev:Even d) (a:ℕ→ℂ):
    Wide.pairForm M K (Wide.columns x) d a=0 :=
  pairForm_of_empty M x K dp (even_sector_empty x dp ev) a

theorem nonsquarefree_pairForm (M x:ℝ) (K:ℕ) {d:ℕ} (dp:0<d) (bad:¬Squarefree d) (a:ℕ→ℂ):
    Wide.pairForm M K (Wide.columns x) d a=0 :=
  pairForm_of_empty M x K dp (nonsquarefree_sector_empty x dp bad) a

end QuadraticLargeSieve.HeathBrownDyadic.Physical
