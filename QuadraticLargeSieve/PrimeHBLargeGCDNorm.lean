import QuadraticLargeSieve.PrimeKernelGaussian
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Gaussian square-kernel-cutoff forms with a real column scale, as
needed when an exact common divisor divides the two column indices. The
positive row variable may be odd or even and never includes zero. -/
noncomputable section
open Finset Function Set ComplexConjugate
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def columns (N:ℝ) : Finset ℕ := (oddSquarefree ⌊2*N⌋₊).filter (fun n:ℕ=>N<(n:ℝ))

theorem mem_columns {N:ℝ} (non:0≤N) {n:ℕ} : n∈columns N ↔ (N<n ∧ (n:ℝ)≤2*N) ∧ Odd n ∧ Squarefree n := by
  classical
  simp only [columns,oddSquarefree,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (by positivity : 0≤2*N)]
  constructor
  · rintro ⟨⟨⟨_,le⟩,o,sq⟩,lt⟩;exact ⟨⟨lt,le⟩,o,sq⟩
  · rintro ⟨⟨lt,le⟩,o,sq⟩;refine ⟨⟨⟨?_,le⟩,o,sq⟩,lt⟩
    exact Nat.one_le_iff_ne_zero.mpr sq.ne_zero

def weight (M:ℝ) (K:ℕ) (m:Positive):ℝ := if K<core m then G M m.val else 0

theorem weight_nonneg (M:ℝ) (K:ℕ) (m:Positive):0≤weight M K m := by
  unfold weight G;split_ifs <;> positivity

theorem weight_summable {M:ℝ} (pos:0<M) (K:ℕ):Summable (weight M K) := by
  have inject : Injective (fun m:Positive=>(m.val:ℤ)):=fun _ _ h=>Subtype.ext (Int.natCast_inj.mp h)
  apply Summable.of_nonneg_of_le (weight_nonneg M K) _ ((G_summable pos).comp_injective inject)
  intro m;change weight M K m≤G M _
  unfold weight;split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

def rowForm (M:ℝ) (K:ℕ) (S:Finset ℕ) (a:ℕ→ℂ) :=
  ∑' m:Positive,weight M K m * ‖transpose S a m.val‖^2

def pairTerm (i j:ℕ) (a:ℕ→ℂ) (m:Positive):ℝ :=
  ((a i*symbol m.val i)*conj (a j*symbol m.val j)).re

def pairForm (M:ℝ) (K:ℕ) (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ) :=
  ∑' m:Positive,weight M K m *
    ∑i∈S, ∑j∈S,if Nat.gcd i j=d then pairTerm i j a m else 0

def B (M N:ℝ) (K:ℕ):ℝ:=sSup (range (fun a:ℕ→ℂ=>rowForm M K (columns N) a/normSq (columns N) a))
def C (M N:ℝ) (K d:ℕ):ℝ:=sSup (range (fun a:ℕ→ℂ=>pairForm M K (columns N) d a/normSq (columns N) a))

theorem symbol_le (m n:ℕ):‖symbol m n‖≤1:=by
  obtain e|e|e:=jacobiSym.trichotomy (m:ℤ) n <;> simp [symbol,e]

theorem row_le (S:Finset ℕ) (a:ℕ→ℂ) (m:Positive):‖transpose S a m.val‖≤∑n∈S,‖a n‖:=by
  exact (norm_sum_le _ _).trans (sum_le_sum (fun n _=>by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le ..)))

theorem summable_bounded {M:ℝ} (pos:0<M) (K:ℕ) {f:Positive→ℝ} {T:ℝ}
    (bd:∀m,|f m|≤T) : Summable (fun m=>weight M K m*f m) := by
  apply Summable.of_norm_bounded ((weight_summable pos K).mul_right T)
  intro m;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (bd m) (weight_nonneg ..)

theorem row_summable {M:ℝ} (pos:0<M) (K:ℕ) (S:Finset ℕ) (a:ℕ→ℂ) :
    Summable (fun m:Positive=>weight M K m * ‖transpose S a m.val‖^2) :=
  summable_bounded pos K (T:=(∑n∈S,‖a n‖)^2) (fun m=>by rw [abs_of_nonneg (sq_nonneg _)];gcongr;exact row_le ..)

theorem pair_abs (i j:ℕ) (a:ℕ→ℂ) (m:Positive) : |pairTerm i j a m|≤‖a i‖*‖a j‖ := by
  apply (Complex.abs_re_le_norm _).trans
  simp only [Complex.norm_conj,norm_mul]
  gcongr <;> exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le ..)

def τ (n:ℕ):ℝ:=n.divisors.card

end QuadraticLargeSieve.HeathBrownDyadic.Wide
