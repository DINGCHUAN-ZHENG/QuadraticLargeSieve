import QuadraticLargeSieve.PrimeHBLeadingPhysical
import QuadraticLargeSieve.PrimeHBLeadingOperator

/-! All high rows, including even kernels, are dominated by ordinary odd
squarefree row operators with multiplicatively twisted coefficients. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading

def highWeight (D K w:ℕ):ℝ:=(gap D K w:ℝ)/Real.sqrt w

theorem odd_part {r U:ℕ} (sf:Squarefree r) (hi:r≤U) :
    ∃q∈({1,2}:Finset ℕ),∃v∈oddSquarefree U, q*v=r := by
  have mem' {n:ℕ} (sn:Squarefree n) (on:Odd n) (le:n≤U):n∈oddSquarefree U:=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero sn.ne_zero,le⟩,on,sn⟩
  obtain ev|od:=Nat.even_or_odd r
  · obtain ⟨v,eq⟩:=ev;rw [←two_mul] at eq;subst r
    have sq:=Nat.squarefree_mul_iff.mp sf
    have vodd:Odd v:=Nat.odd_iff.mpr (by
      have h:=Nat.prime_two.coprime_iff_not_dvd.mp sq.1
      rw [Nat.dvd_iff_mod_eq_zero] at h;omega)
    exact ⟨2,by simp,v,mem' sq.2.2 vodd (by omega),rfl⟩
  · exact ⟨1,by simp,r,mem' sf od hi,one_mul _⟩

theorem high_rows {D K:ℕ} (sd:Squarefree D) (kp:0<K) (f:ℕ→ℝ) (nn:∀n,0≤f n):
    (∑w∈Ioc K (D^2*K),|highWeight D K w| *f w)≤
    (2*Wide.τ D/Real.sqrt K)*∑s∈D.divisors,∑q∈({1,2}:Finset ℕ),∑v∈oddSquarefree (D^2*K),
        f ((s^2*q)*v) := by
  classical
  let U:=D^2*K
  let S:=(Ioc K U).filter (fun w=>gap D K w≠0)
  let T:=D.divisors×ˢ(({1,2}:Finset ℕ)×ˢoddSquarefree U)
  let F (x:ℕ×ℕ×ℕ):ℕ:=(x.1^2*x.2.1)*x.2.2
  let A:=2*Wide.τ D/Real.sqrt K
  have inc:S⊆T.image F:=by
    intro w hw;obtain ⟨_range,g⟩:=mem_filter.mp hw
    obtain ⟨s,ds,r,sr,wr,_,cap⟩:=split_support sd g
    have sp:=Nat.pos_of_mem_divisors ds
    have le:r≤U:=((Nat.le_mul_of_pos_left r (pow_pos sp 2)).trans cap)
    obtain ⟨q,qt,v,vt,m⟩:=odd_part sr le
    exact mem_image.mpr ⟨(s,q,v),mem_product.mpr ⟨ds,mem_product.mpr ⟨qt,vt⟩⟩,by dsimp [F];rw [mul_assoc,m,wr]⟩
  have sqrtK:0<Real.sqrt (K:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast kp)
  have non:0≤A:=by dsimp [A,Wide.τ];positivity
  have eq:(∑w∈Ioc K U,|highWeight D K w| *f w)=∑w∈S,|highWeight D K w| *f w:=by
    rw [show S=(Ioc K U).filter (fun w=>gap D K w≠0) from rfl,sum_filter]
    apply sum_congr rfl;intro w _;by_cases g:gap D K w=0 <;> simp [g,highWeight]
  rw [eq]
  calc _≤∑w∈S,A*f w:=by
          apply sum_le_sum;intro w hw;apply mul_le_mul_of_nonneg_right _ (nn w)
          have kw:K<w:=(mem_Ioc.mp (mem_filter.mp hw).1).1
          rw [highWeight,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
          have av:|(gap D K w:ℝ)|≤2*Wide.τ D:=by unfold Wide.τ;exact_mod_cast gap_bound D K w
          exact div_le_div₀ (by unfold Wide.τ;positivity) av sqrtK (Real.sqrt_le_sqrt (by exact_mod_cast kw.le))
       _=A*∑w∈S,f w:=by rw [mul_sum]
       _≤A*∑x∈T,f (F x):=by
          apply mul_le_mul_of_nonneg_left _ non;apply (sum_le_sum_of_subset_of_nonneg inc (fun w _ _=>nn w)).trans
          exact sum_image_le_of_nonneg (fun w _=>nn w)
       _=_:=by simp only [T,F,sum_product,U,A]

def twistColumns (a:ℕ→ℂ) (s:ℕ) (n:ℕ):ℂ:=a n*symbol s n

theorem shifted (S:Finset ℕ) (a:ℕ→ℂ) (s w:ℕ):
    transpose S a (s*w)=transpose S (twistColumns a s) w := by
  unfold transpose;apply sum_congr rfl;intro n _;simp [twistColumns,symbol,jacobiSym.mul_left,mul_assoc]

theorem shifted_energy (S:Finset ℕ) (a:ℕ→ℂ) (s:ℕ):
    normSq S (twistColumns a s)≤normSq S a:=by
  apply sum_le_sum;intro n _;apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  rw [twistColumns,norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (Separate.jacobi_norm ..)

theorem high_energy {D K H:ℕ} (sd:Squarefree D) (kp:0<K) {S:Finset ℕ} (sub:S⊆oddSquarefree H)
    {E:ℝ} (en:0≤E) (control:∀c:ℕ→ℂ,normSq (oddSquarefree (D^2*K)) (transpose S c)≤E*normSq S c) (a:ℕ→ℂ):
    (∑w∈Ioc K (D^2*K),|highWeight D K w| *‖transpose S a w‖^2)≤
    (4*(Wide.τ D)^2/Real.sqrt K)*E*normSq S a := by
  apply (high_rows sd kp _ (fun _=>sq_nonneg _)).trans
  have each (s q:ℕ): (∑v∈oddSquarefree (D^2*K),‖transpose S a ((s^2*q)*v)‖^2)≤E*normSq S a:=by
    simp only [shifted]
    exact (control _).trans (mul_le_mul_of_nonneg_left (shifted_energy ..) en)
  have non:0≤2*Wide.τ D/Real.sqrt K:=by unfold Wide.τ;positivity
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun s _=>sum_le_sum (fun q _=>each s q))) non).trans_eq
  simp [Wide.τ];ring

end QuadraticLargeSieve.HeathBrownDyadic.Leading
