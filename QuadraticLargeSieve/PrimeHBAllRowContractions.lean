import QuadraticLargeSieve.PrimeHBPointWeights
import QuadraticLargeSieve.PrimeHBPhysicalContractions
import QuadraticLargeSieve.PrimeHBPhysicalWindows

/-! Exact extraction of the common-factor and parity weights from the
physical coefficient windows. -/
noncomputable section
open Finset Function ComplexConjugate ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical
open PrimitiveRows Separate.Windows

def contraction (P Q S:Finset ℕ) (a c:ℕ→ℂ) (r:ℕ→ℕ→ℕ→ℝ):ℂ:=
  gram P Q fun i j=>∑b∈S,a i*c j*symbol b (i*j)*(kernelError (i*j) (r i j b):ℂ)

theorem contraction_data (w:Separate.Partition.Data) (a c:ℕ→ℂ) (r:ℕ→ℕ→ℕ→ℝ):
    contraction w.P w.Q w.S a c r=w.kernelContraction a c r:=rfl

def dualArgument (M:ℝ) (e i j b:ℕ):ℝ:=Real.sqrt ((b:ℝ)*M/(e*i*j))
def directArgument (M:ℝ) (g b:ℕ):ℝ:=(g:ℝ)*Real.sqrt (b/M)

theorem dual_real_scale {M:ℝ} (mp:0<M) {e i j:ℕ} (ep:0<e) (b:ℕ):
    Real.sqrt ((b:ℝ)/scale (i*j) M e)=dualArgument M e i j b:=by
  unfold scale dualArgument;push_cast;congr 1;field_simp <;> ring

theorem kernelError_coprime {d Q:ℕ} (dp:d≠0) (qp:Q≠0) (cp:d.Coprime Q) (r:ℝ):
    kernelError (Q*d) r=∑g∈d.divisors,(μ g:ℝ)*kernelError Q (g*r):=by
  rw [kernelError_split dp qp cp]
  apply sum_congr rfl;intro g _
  apply congrArg (fun z:ℝ=>(μ g:ℝ)*z)
  unfold kernelError
  apply sum_congr rfl;intro h _
  have v:r*((g*h:ℕ):ℝ)=((g:ℝ)*r)*(h:ℝ):=by push_cast;ring
  rw [v]

theorem dual_coefficient {M:ℝ} {e i j:ℕ} (ip:i≠0) (jp:j≠0) (b:ℕ) (a c:ℕ→ℂ):
    a i*c j*((coef (i*j) M e*ch (i*j) b:ℝ):ℂ)=((μ e:ℂ)*(M:ℂ)/e)*
      (halfColumn (twistColumn e a) i*halfColumn (twistColumn e c) j*symbol b (i*j)):=by
  rw [coef];simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,
    ←symbol_cast,halfColumn,twistColumn]
  rw [show symbol e (i*j)=symbol e i*symbol e j from (symbol_cast e _).trans (complex_ch_mul ip jp e),
    Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul];ring

theorem dual_window {d:ℕ} {M:ℝ} (mp:0<M) (K:ℕ) (P Q:Finset ℕ) (a:ℕ→ℂ)
    (pn:∀i∈P,i≠0) (qn:∀j∈Q,j≠0):
    windowForm P Q d a (fun q=>dualError d q M K)=
      (∑e∈d.divisors,((μ e:ℂ)*(M:ℂ)/e)*contraction P Q (cores K)
        (halfColumn (twistColumn e (firstCol a d))) (halfColumn (twistColumn e (lastCol a d))) (dualArgument M e)).re:=by
  let l:=firstCol a d;let r:=lastCol a d
  have fix (i j:ℕ) (ip:i≠0) (jp:j≠0):
      l i*r j*(dualError d (i*j) M K:ℂ)=∑e∈d.divisors,((μ e:ℂ)*(M:ℂ)/e)*
        ∑b∈cores K,halfColumn (twistColumn e l) i*halfColumn (twistColumn e r) j*symbol b (i*j)*
          (kernelError (i*j) (dualArgument M e i j b):ℂ):=by
    simp only [dualError,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
    apply sum_congr rfl;intro e he
    rw [←core_subtype_sum K]
    simp only [mul_sum,error,Complex.ofReal_mul,dual_real_scale mp (Nat.pos_of_mem_divisors he)]
    apply sum_congr rfl;intro b _
    have eq:=dual_coefficient (M:=M) (e:=e) ip jp b.val l r
    simp only [Complex.ofReal_mul] at eq
    linear_combination (kernelError (i*j) (dualArgument M e i j b.val):ℂ)*eq
  change gram P Q (fun i j=>Wide.scalar (d*i) (d*j) a*dualError d (i*j) M K)=_
  simp only [scalar_complex]
  rw [gram_real];congr 1
  calc _=gram P Q (fun i j=>∑e∈d.divisors,((μ e:ℂ)*(M:ℂ)/e)*
         ∑b∈cores K,halfColumn (twistColumn e l) i*halfColumn (twistColumn e r) j*symbol b (i*j)*
          (kernelError (i*j) (dualArgument M e i j b):ℂ)):=gram_congr _ _ _ _ (fun i hi j hj _=>fix i j (pn i hi) (qn j hj))
       _=_:=by rw [gram_sum];simp only [gram_mul,contraction,l,r]

theorem direct_window {d:ℕ} (dp:d≠0) (M:ℝ) (K:ℕ) (P Q:Finset ℕ) (a:ℕ→ℂ)
    (pn:∀i∈P,i≠0 ∧ d.Coprime i) (qn:∀j∈Q,j≠0 ∧ d.Coprime j):
    windowForm P Q d a (fun q=>directError d q M K)=
      (∑g∈d.divisors,(μ g:ℂ)*contraction P Q ((cores K).filter (·.Coprime d))
        (firstCol a d) (lastCol a d) (fun _ _ b=>directArgument M g b)).re:=by
  let l:=firstCol a d;let r:=lastCol a d
  have fix (i j:ℕ) (hi:i∈P) (hj:j∈Q):l i*r j*(directError d (i*j) M K:ℂ)=
      ∑g∈d.divisors,(μ g:ℂ)*∑b∈(cores K).filter (·.Coprime d),l i*r j*symbol b (i*j)*
        (kernelError (i*j) (directArgument M g b):ℂ):=by
    have qp:=mul_ne_zero (pn i hi).1 (qn j hj).1
    have cop: d.Coprime (i*j):=(pn i hi).2.mul_right (qn j hj).2
    simp only [directError,maskedError,Complex.ofReal_sum,mul_sum,sum_filter]
    simp_rw [←core_subtype_sum K, sum_comm (s:=d.divisors) (t:=smallCores K)]
    apply sum_congr rfl;intro b _
    by_cases keep:b.val.Coprime d
    · simp only [if_pos keep,kernelError_coprime dp qp cop,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,mul_sum,
        ←symbol_cast,directArgument]
      apply sum_congr rfl;intro g _;ring
    · simp only [if_neg keep,Complex.ofReal_zero,mul_zero,sum_const_zero]
  change gram P Q (fun i j=>Wide.scalar (d*i) (d*j) a*directError d (i*j) M K)=_
  simp only [scalar_complex];rw [gram_real];congr 1
  calc _=gram P Q (fun i j=>∑g∈d.divisors,(μ g:ℂ)*∑b∈(cores K).filter (·.Coprime d),l i*r j*symbol b (i*j)*
        (kernelError (i*j) (directArgument M g b):ℂ)):=gram_congr _ _ _ _ (fun i hi j hj _=>fix i j hi hj)
       _=_:=by rw [gram_sum];simp only [gram_mul,contraction,l,r]

end QuadraticLargeSieve.HeathBrownDyadic.Physical
