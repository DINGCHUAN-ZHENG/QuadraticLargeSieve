import QuadraticLargeSieve.PrimeHBLargeGCDDescent

/-! Monochromatic column forms for the positive (one-sided) Gaussian.
Columns in a single residue class modulo four give an even correlation
character. No odd character is silently replaced by its even part. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def Mono (a:ℕ→ℂ):Prop := ∃r:ℕ, (r=1 ∨ r=3) ∧ ∀n,n%4≠r→a n=0
def mask (r:ℕ) (a:ℕ→ℂ) (n:ℕ) : ℂ := if n%4=r then a n else 0
theorem mono_mask {r:ℕ} (h:r=1 ∨ r=3) (a:ℕ→ℂ):Mono (mask r a):=
  ⟨r,h,fun n hn=>if_neg hn⟩

def Csame (M N:ℝ) (K d:ℕ):ℝ:=sSup (Set.range (fun a:{u:ℕ→ℂ // Mono u}=>
  pairForm M K (columns N) d a.val/normSq (columns N) a.val))

theorem Csame_bounds {M:ℝ} (N:ℝ) (pos:0<M) (K d:ℕ) :
    BddAbove (Set.range (fun a:{u:ℕ→ℂ // Mono u}=>pairForm M K (columns N) d a.val/normSq (columns N) a.val)) := by
  apply (C_bounds N pos K d).mono; rintro _ ⟨v,rfl⟩;exact Set.mem_range_self v.val

theorem Csame_nonnegative {M:ℝ} (N:ℝ) (pos:0<M) (K d:ℕ):0≤Csame M N K d := by
  apply le_csSup (Csame_bounds N pos K d);exact ⟨⟨fun _=>0,1,Or.inl rfl,fun _ _=>rfl⟩,by simp [normSq]⟩

theorem Csame_le {M N:ℝ} {K d:ℕ} {L:ℝ} (pn:0≤L)
    (bound:∀a:ℕ→ℂ,Mono a→pairForm M K (columns N) d a≤L*normSq (columns N) a) :
    Csame M N K d≤L := by
  letI : Nonempty {u:ℕ→ℂ // Mono u} := ⟨fun _=>0,1,Or.inl rfl,fun _ _=>rfl⟩
  apply csSup_le (Set.range_nonempty _);rintro _ ⟨⟨a,mono⟩,rfl⟩
  change pairForm M K (columns N) d a/normSq (columns N) a≤L
  rcases (sum_nonneg (s:=columns N) (fun i _=>sq_nonneg ‖a i‖)).eq_or_lt with z|p
  · change 0=normSq _ _ at z;simpa [←z] using pn
  · exact (div_le_iff₀ p).mpr (bound a mono)

theorem control_same {M:ℝ} (N:ℝ) (pos:0<M) (K d:ℕ) {a:ℕ→ℂ} (mono:Mono a):
    pairForm M K (columns N) d a≤Csame M N K d*normSq (columns N) a := by
  rcases (sum_nonneg (s:=columns N) (fun i _=>sq_nonneg ‖a i‖)).eq_or_lt with z|p
  · change 0=normSq _ _ at z;simpa [←z] using control_C N pos K d a
  · exact (div_le_iff₀ p).mp (le_csSup (Csame_bounds N pos K d) (Set.mem_range_self (⟨a,mono⟩:{u:ℕ→ℂ // Mono u})))

private theorem cases_mod {N:ℝ} (nn:0≤N) {n:ℕ} (mem:n∈columns N):n%4=1 ∨ n%4=3 := by
  have odd:=((mem_columns nn).mp mem).2.1
  rw [Nat.odd_iff] at odd;omega

theorem mask_energy {N:ℝ} (nn:0≤N) (a:ℕ→ℂ):
    normSq (columns N) (mask 1 a)+normSq (columns N) (mask 3 a)=normSq (columns N) a:=by
  simp only [normSq,←sum_add_distrib];apply sum_congr rfl;intro n hn
  rcases cases_mod nn hn with h|h <;> simp [mask,h]

theorem split_gaussian {M N:ℝ} (pos:0<M) (nn:0≤N) (K:ℕ) (a:ℕ→ℂ):
    rowForm M K (columns N) a≤2*(rowForm M K (columns N) (mask 1 a)+rowForm M K (columns N) (mask 3 a)):=by
  let S:=columns N
  have sp (m:Positive):transpose S a m.val=transpose S (mask 1 a) m.val+transpose S (mask 3 a) m.val := by
    simp only [transpose,←sum_add_distrib];apply sum_congr rfl;intro n hn
    rcases cases_mod nn hn with h|h <;> simp [mask,h]
  have r (m:Positive): ‖transpose S a m.val‖^2≤2*(‖transpose S (mask 1 a) m.val‖^2+‖transpose S (mask 3 a) m.val‖^2):=by
    rw [sp];generalize transpose S (mask 1 a) m.val=x,transpose S (mask 3 a) m.val=y
    nlinarith [sq_nonneg (‖x‖-‖y‖),sq_le_sq₀ (norm_nonneg (x+y)) (add_nonneg (norm_nonneg x) (norm_nonneg y)) |>.mpr (norm_add_le x y)]
  have b:=row_summable pos K S (mask 1 a)
  have c:=row_summable pos K S (mask 3 a)
  change _≤2*((∑'m:Positive,weight M K m*‖transpose S (mask 1 a) m.val‖^2)+(∑'m:Positive,weight M K m*‖transpose S (mask 3 a) m.val‖^2))
  rw [←b.tsum_add c,←tsum_mul_left]
  apply Summable.tsum_le_tsum _ (row_summable pos K S a) ((b.add c).mul_left 2)
  intro m;have h:=mul_le_mul_of_nonneg_left (r m) (weight_nonneg M K m);linarith

end QuadraticLargeSieve.HeathBrownDyadic.Wide
