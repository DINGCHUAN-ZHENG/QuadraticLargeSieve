import QuadraticLargeSieve.PrimeHBLargeGCDControls

/-! Removing a common divisor gives exactly the shorter dyadic column
scale N/e, including the fractional endpoints. The same true rows and
squarefree-kernel cutoff enter on both sides. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def multiples (S:Finset ℕ) (e:ℕ):=S.filter (fun n=>e∣n)
def coeff (N:ℝ) (e:ℕ) (a:ℕ→ℂ) (b:ℕ):ℂ:=if e*b∈columns N then a (e*b) else 0

private theorem quotient_mem {N:ℝ} (nn:0≤N) {e n:ℕ} (pos:0<e) (hn:n∈columns N) (di:e∣n) :
    n/e∈columns (N/e) := by
  obtain ⟨b,rfl⟩:=di;rw [Nat.mul_div_cancel_left _ pos]
  have ef:(0:ℝ)<e:=by exact_mod_cast pos
  obtain ⟨⟨lo,hi⟩,odd,sq⟩:=(mem_columns nn).mp hn
  push_cast at lo hi
  apply (mem_columns (div_nonneg nn ef.le)).mpr
  refine ⟨⟨(div_lt_iff₀ ef).mpr (by linarith only [lo]),?_⟩,Nat.Odd.of_mul_right odd,sq.squarefree_of_dvd (dvd_mul_left ..)⟩
  rw [←mul_div_assoc];apply (le_div_iff₀ ef).mpr;linarith only [hi]

theorem reindex {A:Type*} [AddCommMonoid A] {N:ℝ} (nn:0≤N) {e:ℕ} (ep:0<e)
    (F:ℕ→A) : (∑n∈multiples (columns N) e,F n)=∑b∈columns (N/e),if e*b∈columns N then F (e*b) else 0 := by
  rw [←sum_filter]
  apply sum_nbij' (fun n=>n/e) (fun b=>e*b)
  · intro n hn;obtain ⟨hn,d⟩:=mem_filter.mp hn
    exact mem_filter.mpr ⟨quotient_mem nn ep hn d,by rwa [Nat.mul_div_cancel' d]⟩
  · intro b hb;exact mem_filter.mpr ⟨(mem_filter.mp hb).2,dvd_mul_right ..⟩
  · intro n hn;exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro b _;exact Nat.mul_div_cancel_left _ ep
  · intro n hn;rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem cofactor_energy {N:ℝ} (nn:0≤N) {e:ℕ} (ep:0<e) (a:ℕ→ℂ) :
    normSq (columns (N/e)) (coeff N e a)=normSq (multiples (columns N) e) a := by
  rw [normSq,normSq,reindex nn ep];apply sum_congr rfl;intro b hb
  by_cases h:e*b∈columns N <;> simp [coeff,h]

theorem cofactor_row {N:ℝ} (nn:0≤N) {e:ℕ} (ep:0<e) (a:ℕ→ℂ) (m:Positive):
    transpose (multiples (columns N) e) a m.val=symbol m.val e * transpose (columns (N/e)) (coeff N e a) m.val := by
  rw [transpose,transpose,reindex nn ep,mul_sum];apply sum_congr rfl;intro b hb
  by_cases h:e*b∈columns N
  · have bp:=((mem_columns (div_nonneg nn (Nat.cast_nonneg e))).mp hb).2.2.ne_zero
    simp only [coeff,h,if_true,symbol,jacobiSym.mul_right' _ ep.ne' bp,Int.cast_mul];ring
  · simp [coeff,h]

theorem cofactor_bound {M N:ℝ} (pos:0<M) (nn:0≤N) (K:ℕ) {e:ℕ} (ep:0<e) (a:ℕ→ℂ):
    rowForm M K (multiples (columns N) e) a≤B M (N/e) K * normSq (multiples (columns N) e) a := by
  rw [←cofactor_energy nn ep]
  apply le_trans _ (control_B _ pos K _)
  apply Summable.tsum_le_tsum (fun m=>?_) (row_summable pos ..) (row_summable pos ..)
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
  rw [cofactor_row nn ep,norm_mul]
  gcongr;exact mul_le_of_le_one_left (norm_nonneg _) (symbol_le ..)

end QuadraticLargeSieve.HeathBrownDyadic.Wide
