import QuadraticLargeSieve.PrimeHBLeadingHigh
import QuadraticLargeSieve.PrimeHBGramDivisors

/-! Removal of the coprimality condition on the two *cofactor* columns.
The original high-row sign is retained until after the quadratic expansion. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading
open PrimitiveRows

def coprimeRow (S:Finset ℕ) (a:ℕ→ℂ) (w:ℕ):ℝ :=
  ∑i∈S,∑j∈S,if i.Coprime j then Wide.scalar i j a*ch (i*j) w else 0

theorem coprime_row {S:Finset ℕ} {H:ℕ} (sub:S⊆oddSquarefree H) (a:ℕ→ℂ) (w:Positive):
    coprimeRow S a w.val=∑h∈range (H+1),(μ h:ℝ)*‖transpose (Wide.multiples S h) a w.val‖^2 := by
  simp_rw [←Wide.restricted,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro i hi;rw [sum_comm];apply sum_congr rfl;intro j hj
  have ip:=(metadata (sub hi)).1
  have jp:=(metadata (sub hj)).1
  have eq:Wide.pairTerm i j a w=Wide.scalar i j a*ch (i*j) w.val:=by
    rw [Wide.pairFactor];simp [J,ch,jacobiSym.mul_right' _ (Nat.ne_zero_of_lt ip) (Nat.ne_zero_of_lt jp)]
  have cop (i j:ℕ) (ip:0 < i) (ih:i≤H):
      (∑h∈range (H+1),if h∣i ∧ h∣j then (μ h:ℝ) else 0)=(if i.Coprime j then (1:ℝ) else 0):=by
    have z:=congrArg Complex.re (Separate.coprime_test ip.ne' ih j)
    simpa only [Complex.re_sum,apply_ite Complex.re,Complex.intCast_re,Complex.zero_re,Complex.one_re] using z
  rw [show (if i.Coprime j then Wide.scalar i j a*ch (i*j) w.val else 0)=
    (if i.Coprime j then (1:ℝ) else 0)*Wide.pairTerm i j a w by split_ifs <;> simp [eq],
    ←cop i j ip (metadata (sub hi)).2.1,sum_mul]
  apply sum_congr rfl;intro h _;split_ifs <;> simp

theorem row_bound {S:Finset ℕ} {H:ℕ} (sub:S⊆oddSquarefree H) (a:ℕ→ℂ) (w:Positive):
    |coprimeRow S a w.val|≤∑h∈range (H+1),‖transpose (Wide.multiples S h) a w.val‖^2 := by
  rw [coprime_row sub];apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro h _
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖transpose (Wide.multiples S h) a w.val‖)]
  exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast (abs_moebius_le_one (n:=h)))

theorem multiples_mass (S:Finset ℕ) (a:ℕ→ℂ) (H:ℕ) (nz:∀n∈S,n≠0):
    (∑h∈range (H+1),normSq (Wide.multiples S h) a)≤∑n∈S,Wide.τ n*‖a n‖^2 := by
  simp only [normSq,Wide.multiples,sum_filter];rw [sum_comm];apply sum_le_sum;intro n hn
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold Wide.τ
  exact_mod_cast (card_le_card (show (range (H+1)).filter (·∣n)⊆n.divisors from
    fun h mem=>Nat.mem_divisors.mpr ⟨(mem_filter.mp mem).2,nz n hn⟩))

theorem weighted_gram {D K H:ℕ} (sd:Squarefree D) (kp:0<K) {S:Finset ℕ} (sub:S⊆oddSquarefree H)
    {E:ℝ} (en:0≤E) (control:∀T⊆oddSquarefree H,∀c:ℕ→ℂ,normSq (oddSquarefree (D^2*K)) (transpose T c)≤E*normSq T c) (a:ℕ→ℂ):
    |∑w∈Ioc K (D^2*K),highWeight D K w*coprimeRow S a w|≤
    (4*(Wide.τ D)^2/Real.sqrt K)*E*(∑n∈S,Wide.τ n*‖a n‖^2) := by
  let A:=4*(Wide.τ D)^2/Real.sqrt K*E
  have nn:0≤A:=by dsimp [A];positivity
  apply (abs_sum_le_sum_abs ..).trans
  calc _≤∑w∈Ioc K (D^2*K),∑h∈range (H+1),|highWeight D K w| * ‖transpose (Wide.multiples S h) a w‖^2:=by
          apply sum_le_sum;intro w hw;rw [abs_mul,←mul_sum]
          exact mul_le_mul_of_nonneg_left (row_bound sub a ⟨w,lt_trans kp (mem_Ioc.mp hw).1⟩) (abs_nonneg _)
       _≤∑h∈range (H+1),A*normSq (Wide.multiples S h) a:=by
          rw [sum_comm];apply sum_le_sum;intro h _
          have t:Wide.multiples S h ⊆ oddSquarefree H :=fun _ hn=>sub (mem_filter.mp hn).1
          exact high_energy sd kp t en (control _ t) a
       _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (multiples_mass _ a H (fun n hn=>(Nat.ne_zero_of_lt (metadata (sub hn)).1))) nn

end QuadraticLargeSieve.HeathBrownDyadic.Leading
