import QuadraticLargeSieve.PrimeHBGramWindows
import QuadraticLargeSieve.PrimeQuarticWeighted

/-! The exact Gaussian weights with their dyadic gains. For the dual
kernel the factor (ij)^{-1/2} cancels the long-argument power exactly. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Windows
open Quartic
variable (W:Windows)

def halfColumn (a:ℕ→ℂ) (n:ℕ):ℂ:=a n/(Real.sqrt n:ℂ)
def longWeight (z:ℝ):ℂ:=expWeight 1 z*rawR z

theorem real_argument {T n m:ℝ} (tp:0<T) (np:0<n) (mp:0<m):
    Real.exp (Real.log T+(-1/2)*Real.log n+(-1/2)*Real.log m)=T/(Real.sqrt n*Real.sqrt m):=by
  rw [show Real.log T+(-1/2)*Real.log n+(-1/2)*Real.log m=Real.log (T/(Real.sqrt n*Real.sqrt m)) by
    rw [Real.log_div tp.ne' (mul_ne_zero (Real.sqrt_pos.mpr np).ne' (Real.sqrt_pos.mpr mp).ne'),
      Real.log_mul (Real.sqrt_pos.mpr np).ne' (Real.sqrt_pos.mpr mp).ne',Real.log_sqrt np.le,Real.log_sqrt mp.le];ring]
  exact Real.exp_log (div_pos tp (mul_pos (Real.sqrt_pos.mpr np) (Real.sqrt_pos.mpr mp)))

theorem raw_value {y:ℝ} (p:0<y):rawR (Real.log y)=(quartSum y:ℂ)-quartMass/y:=by
  rw [rawR,logR,remainder,Real.exp_log p];ring

theorem dual_change (a c:ℕ→ℂ) (d b:ℕ) {t:ℝ} (tp:0<t):
    W.row (halfColumn a) (halfColumn c) d b rawR (Real.log t) (-1/2) (-1/2)=
      (t:ℂ)⁻¹*W.row a c d b longWeight (Real.log t) (-1/2) (-1/2):=by
  unfold row weightedRow
  rw [mul_sum];apply sum_congr rfl;intro i hi
  rw [mul_sum];apply sum_congr rfl;intro j hj
  by_cases ok:admissible d W.fst W.snd i j
  · simp only [if_pos ok,halfColumn,longWeight,expWeight,one_mul]
    have ip:0<(i:ℝ):=by exact_mod_cast lt_trans W.left_pos (block_mem_exact.mp (W.left_in hi)).1
    have jp:0<(j:ℝ):=by exact_mod_cast lt_trans W.right_pos (block_mem_exact.mp (W.right_in hj)).1
    rw [real_argument tp ip jp]
    push_cast
    have tn:(t:ℂ)≠0:=by exact_mod_cast tp.ne'
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring_nf;simp [mul_assoc,tn]
  · simp [ok]

theorem primal_change (a c:ℕ→ℂ) (d b:ℕ) {t:ℝ} (tp:0<t):
    W.row a c d b rawR (Real.log t) 0 0=(t:ℂ)⁻¹*W.row a c d b longWeight (Real.log t) 0 0:=by
  unfold row weightedRow;rw [mul_sum];apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _
  by_cases ok:admissible d W.fst W.snd i j
  · simp only [if_pos ok,longWeight,expWeight,one_mul,zero_mul,add_zero,Real.exp_log tp]
    field_simp [(by exact_mod_cast tp.ne':(t:ℂ)≠0)] <;> ring
  · simp [ok]

private theorem half_scaled (a c:ℕ→ℂ):
    W.cost (halfColumn a) (halfColumn c)≤(Real.sqrt W.N)⁻¹*(Real.sqrt W.L)⁻¹*W.cost a c:=by
  apply W.cost_scaled a c _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  all_goals
    intro n hn
    rw [halfColumn,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  · apply inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr W.left_pos))
    exact Real.sqrt_le_sqrt (by exact_mod_cast (block_mem_exact.mp (W.left_in hn)).1.le)
  · apply inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr W.right_pos))
    exact Real.sqrt_le_sqrt (by exact_mod_cast (block_mem_exact.mp (W.right_in hn)).1.le)

private theorem phase_pos (z:ℝ):0≤1+|z| * Real.log 2:=by positivity

/-- A common lower bound on the scale is only needed on divisor rows
actually meeting the two prescribed gcd ranges. -/
theorem gaussian_bounds:∃C:ℝ,0<C ∧ ∀W:Windows,∀(a c:ℕ→ℂ) (T:ℕ→ℕ→ℝ) (Y:ℝ),0<Y→
    (∀d∈W.divisors,∀b∈W.rows,0<T d b)→
    (∀d∈W.divisors,∀b∈W.rows,W.active d→Y≤T d b)→
    let r:=fun d b=>Real.log (T d b)
    W.total a c rawR r 0 0≤C*min 1 Y⁻¹*W.cost a c ∧
    W.total (halfColumn a) (halfColumn c) rawR r (-1/2) (-1/2)≤
      C*min ((Real.sqrt W.N)⁻¹*(Real.sqrt W.L)⁻¹) Y⁻¹*W.cost a c:=by
  obtain ⟨A,an,⟨f⟩⟩:=smooth_raw
  obtain ⟨B,bn,⟨g⟩⟩:=smooth_long
  let V:ℝ:=(1+|(-1/2:ℝ)| * Real.log 2)^2
  let C:ℝ:=1+(1+V)*max A B
  have one:1≤V:=by
    dsimp [V]
    apply one_le_pow₀
    exact le_add_of_nonneg_right (by positivity)
  have upper0:max A B≤C:=by dsimp [C];nlinarith [mul_nonneg (show 0≤V by linarith) (an.trans (le_max_left A B))]
  have upper:max A B*V≤C:=by dsimp [C];nlinarith [an.trans (le_max_left A B)]
  refine ⟨C,by dsimp [C];have h:0≤max A B:=an.trans (le_max_left A B);positivity,?_⟩
  intro W a c T Y yp tp yl
  let r:=fun d b=>Real.log (T d b)
  let E:=W.cost a c
  have N:E≥0:=W.nonnegative a c
  have small (d:ℕ) (hd:d∈W.divisors) (b:ℕ) (hb:b∈W.rows) (act:W.active d):
      ‖((T d b:ℝ):ℂ)⁻¹‖≤Y⁻¹:=by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tp d hd b hb)]
    exact inv_anti₀ yp (yl d hd b hb act)
  have plain (p q:ℕ→ℂ) {G:ℝ→ℂ} {L:ℝ} (s:SmoothWeight G L):
      W.total p q G r 0 0≤L*W.cost p q:=by simpa using W.bound p q s r 0 0
  have half (p q:ℕ→ℂ) {G:ℝ→ℂ} {L:ℝ} (s:SmoothWeight G L):
      W.total p q G r (-1/2) (-1/2)≤(L*V)*W.cost p q:=by
    apply (W.bound p q s r (-1/2) (-1/2)).trans_eq;dsimp [V];ring
  have p1:W.total a c rawR r 0 0≤C*1*E:=by
    simpa [E] using (plain a c f).trans (mul_le_mul_of_nonneg_right ((le_max_left A B).trans upper0) N)
  have p2:W.total a c rawR r 0 0≤C*Y⁻¹*E:=by
    apply (W.scale_rows a c a c rawR longWeight r 0 0 _ (inv_nonneg.mpr yp.le) small
      (fun d hd b hb=>W.primal_change a c d b (tp d hd b hb))).trans
    calc _ ≤ Y⁻¹*(C*E):=mul_le_mul_of_nonneg_left ((plain a c g).trans
            (mul_le_mul_of_nonneg_right ((le_max_right A B).trans upper0) N)) (inv_nonneg.mpr yp.le)
         _=_:=by ring
  let k:ℝ:=(Real.sqrt W.N)⁻¹*(Real.sqrt W.L)⁻¹
  have AB (w:ℝ) (hh:w≤max A B):w*V≤C:=(mul_le_mul_of_nonneg_right hh (by linarith)).trans upper
  have d1:W.total (halfColumn a) (halfColumn c) rawR r (-1/2) (-1/2)≤C*k*E:=by
    apply (half _ _ f).trans
    exact (mul_le_mul (AB A (le_max_left ..)) (W.half_scaled a c) (W.nonnegative ..) (by linarith [an.trans (le_max_left A B)] : 0≤C)).trans_eq (by dsimp [E,k];ring)
  have d2:W.total (halfColumn a) (halfColumn c) rawR r (-1/2) (-1/2)≤C*Y⁻¹*E:=by
    apply (W.scale_rows _ _ a c rawR longWeight r (-1/2) (-1/2) _ (inv_nonneg.mpr yp.le) small
      (fun d hd b hb=>W.dual_change a c d b (tp d hd b hb))).trans
    exact (mul_le_mul_of_nonneg_left ((half a c g).trans (mul_le_mul_of_nonneg_right (AB B (le_max_right ..)) N))
      (inv_nonneg.mpr yp.le)).trans_eq (by ring)
  constructor
  · rcases le_total 1 Y⁻¹ with h|h
    · simpa [min_eq_left h] using p1
    · simpa [min_eq_right h] using p2
  · rcases le_total k Y⁻¹ with h|h
    · exact (min_eq_left h).symm ▸ d1
    · exact (min_eq_right h).symm ▸ d2

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Windows
