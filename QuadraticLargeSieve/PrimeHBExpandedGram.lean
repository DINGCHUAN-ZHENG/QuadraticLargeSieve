import QuadraticLargeSieve.PrimeHBSquarefreeRows
import QuadraticLargeSieve.PrimeHBSectorAssembly

/-! Exact finite reordering of the ramified, squarefree-row and primitive
divisor sums. The original coprimality gate on the coefficient pair is kept. -/
noncomputable section
open Finset Function ComplexConjugate ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical

def gram {R:Type*} [AddCommMonoid R] (P Q:Finset ℕ) (f:ℕ→ℕ→R):R:=
  ∑i∈P,∑j∈Q,if i.Coprime j then f i j else 0

theorem gram_congr {R:Type*} [AddCommMonoid R] (P Q:Finset ℕ) (f g:ℕ→ℕ→R)
    (h:∀i∈P,∀j∈Q,i.Coprime j→f i j=g i j):gram P Q f=gram P Q g:=by
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  change (if i.Coprime j then f i j else 0)=(if i.Coprime j then g i j else 0)
  split_ifs with c;exact h i hi j hj c;rfl

theorem gram_sum {R α:Type*} [AddCommMonoid R] (P Q:Finset ℕ) (U:Finset α) (f:α→ℕ→ℕ→R):
    gram P Q (fun i j=>∑g∈U,f g i j)=∑g∈U,gram P Q (f g):=by
  simp only [gram,ite_sum_zero];simp_rw [sum_comm (s:=Q) (t:=U)];rw [sum_comm (s:=P) (t:=U)]

theorem gram_real (P Q:Finset ℕ) (f:ℕ→ℕ→ℂ):
    gram P Q (fun i j=>(f i j).re)=(gram P Q f).re:=by
  unfold gram;simp only [Complex.re_sum];apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;change (if i.Coprime j then (f i j).re else 0)=(if i.Coprime j then f i j else 0).re
  split_ifs <;> rfl

theorem gram_mul (P Q:Finset ℕ) (z:ℂ) (f:ℕ→ℕ→ℂ):
    gram P Q (fun i j=>z*f i j)=z*gram P Q f:=by
  simp only [gram,mul_sum,mul_ite,mul_zero]

def rawRow (P Q:Finset ℕ) (a c:ℕ→ℂ) (h b:ℕ) (T u v:ℝ):ℂ:=
  gram P Q (fun i j=>if h∣i*j then (a i*c j*symbol b (i*j))*
    Quartic.rawR (Real.log T+u*Real.log i+v*Real.log j) else 0)

theorem rawRow_eq {H L:ℕ} (P Q:Finset ℕ) (p:∀i∈P,0 < i ∧ i≤H) (q:∀j∈Q,0<j ∧ j≤L)
    (a c:ℕ→ℂ) (h b:ℕ) (T u v:ℝ):
    rawRow P Q a c h b T u v=Separate.weightedRow P Q (range (H+1)) (range (L+1))
      a c h b Quartic.rawR (Real.log T) u v:=by
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  have x:h.gcd i∈range (H+1):=mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (p i hi).1 (Nat.gcd_dvd_right h i)).trans (p i hi).2))
  have y:h.gcd j∈range (L+1):=mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (q j hj).1 (Nat.gcd_dvd_right h j)).trans (q j hj).2))
  by_cases cp:i.Coprime j <;> by_cases dv:h∣i*j <;> simp [Separate.admissible,cp,dv,x,y]

theorem extend_divisors {R:Type*} [AddCommMonoid R] {n U:ℕ} (np:0<n) (lim:n≤U) (f:ℕ→R):
    ∑h∈n.divisors,f h=∑h∈Icc 1 U,if h∣n then f h else 0:=by
  rw [←sum_filter];congr 1;ext h;simp only [mem_filter,mem_Icc,Nat.mem_divisors,np.ne',ne_eq,not_false_eq_true,and_true]
  exact ⟨fun d=>⟨⟨Nat.pos_of_dvd_of_pos d np,(Nat.le_of_dvd np d).trans lim⟩,d⟩,fun e=>e.2⟩

theorem gram_divisors {R:Type*} [AddCommMonoid R] (P Q:Finset ℕ) (U:ℕ)
    (p:∀i∈P,∀j∈Q,0 < i*j ∧ i*j≤U) (f:ℕ→ℕ→ℕ→R):
    gram P Q (fun i j=>∑h∈(i*j).divisors,f h i j)=
      ∑h∈Icc 1 U,gram P Q (fun i j=>if h∣i*j then f h i j else 0):=by
  rw [←gram_sum];apply gram_congr;intro i hi j hj _;exact extend_divisors (p i hi j hj).1 (p i hi j hj).2 _

def firstCol (a:ℕ→ℂ) (d:ℕ) (i:ℕ):ℂ:=a (d*i)
def lastCol (a:ℕ→ℂ) (d:ℕ) (j:ℕ):ℂ:=conj (a (d*j))

theorem scalar_complex (d i j:ℕ) (a:ℕ→ℂ) (r:ℝ):
    Wide.scalar (d*i) (d*j) a*r=(firstCol a d i*lastCol a d j*(r:ℂ)).re:=by
  simp [Wide.scalar,firstCol,lastCol,Complex.mul_re]

theorem symbol_cast (s n:ℕ):symbol s n=(PrimitiveRows.ch n s:ℂ):=by
  simp only [symbol,PrimitiveRows.ch,Complex.ofReal_intCast]

theorem rawR_real (z:ℝ):(Quartic.rawR z).im=0:=by
  have h:=PrimitiveRows.raw_evaluation (Real.exp_pos z)
  rw [Real.log_exp] at h;rw [h];rfl

end QuadraticLargeSieve.HeathBrownDyadic.Physical
