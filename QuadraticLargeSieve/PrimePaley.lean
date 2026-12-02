import QuadraticLargeSieve.PrimeGraphPeriods
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic

/-! Sharp correlations of translates of the genuine quadratic character
and the real second moment of its convolution on a finite field. -/
noncomputable section
open Set Function Finset
namespace QuadraticLargeSieve.Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def ch (a : F) : ℝ := (quadraticChar F a : ℤ)

theorem correlation (odd : ringChar F≠2) (a b : F) :
    ∑x:F,ch (x-a)*ch (x-b)=(if a=b then (Fintype.card F:ℝ) else 0)-1 := by
  classical
  let χ:=quadraticChar F
  by_cases e : a=b
  · subst b
    simp only [if_true]
    have point (x:F) : ch (x-a)*ch (x-a)=1-(if x=a then 1 else 0:ℝ) := by
      by_cases he : x=a
      · simp [he,ch]
      · rw [if_neg he,sub_zero,←pow_two]
        unfold ch;exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr he)
    simp only [point,sum_sub_distrib]
    simp
  · rw [if_neg e,zero_sub]
    let d:=b-a
    have nz : d≠0:=sub_ne_zero.mpr (Ne.symm e)
    let T : F≃F:=(Equiv.mulLeft₀ d nz).trans (Equiv.addRight a)
    have hT (x:F) : T x=d*x+a:=rfl
    have jc:=jacobiSum_nontrivial_inv (quadraticChar_ne_one (F:=F) odd)
    rw [(quadraticChar_isQuadratic F).inv] at jc
    have scale (x:F) : χ (T x-a)*χ (T x-b)=(χ (-1))*((χ x)*(χ (1-x))) := by
      have one : T x-a=d*x:=by rw [hT];ring
      have two : T x-b=(-1)*(d*(1-x)):=by rw [hT];dsimp [d];ring
      rw [one,two,map_mul,map_mul,map_mul]
      have u : (χ d)^2=1:=quadraticChar_sq_one nz
      linear_combination (χ (-1)*χ x*χ (1-x))*u
    have G : ∑ x:F,χ (x-a)*χ (x-b) = -1 := by
      rw [←T.sum_comp (fun x=>χ (x-a)*χ (x-b))]
      simp only [scale,←Finset.mul_sum]
      change χ (-1)*jacobiSum χ χ= -1
      rw [jc]
      have hn : (χ (-1))^2=1:=quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
      linarith [show χ (-1)* -(χ (-1))= -(χ (-1))^2 by ring]
    unfold ch;dsimp [χ] at G;exact_mod_cast G

def transform (f : F→ℝ) (t:F) := ∑i:F, ch (t-i)*f i

theorem energy (odd : ringChar F≠2) (f : F→ℝ) :
    ∑ t:F,(transform f t)^2=(Fintype.card F:ℝ)*(∑ i:F,(f i)^2)-(∑i:F,f i)^2 := by
  classical
  calc
    _ = ∑ t:F,∑i:F,∑j:F,ch (t-i)*ch (t-j)*(f i*f j) := by
        apply sum_congr rfl;intro t _;unfold transform
        rw [pow_two,sum_mul_sum];simp only [mul_assoc,mul_left_comm,mul_comm]
    _ = ∑ i:F,∑j:F,(∑t:F,ch (t-i)*ch (t-j))*(f i*f j) := by
        rw [Finset.sum_comm]
        apply sum_congr rfl;intro i _;rw [Finset.sum_comm];simp only [sum_mul]
    _ = _ := by
        simp_rw [correlation odd,sub_mul,sum_sub_distrib]
        simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,←Finset.mul_sum,
          ←pow_two]
        simp only [one_mul,←sum_mul,pow_two]

theorem energy_le (odd : ringChar F≠2) (f : F→ℝ) :
    ∑ t:F,(transform f t)^2 ≤ (Fintype.card F:ℝ)*∑i:F,(f i)^2 := by
  rw [energy odd];linarith [sq_nonneg (∑i:F,f i)]

end QuadraticLargeSieve.Paley
