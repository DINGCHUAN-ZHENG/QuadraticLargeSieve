import QuadraticLargeSieve.PrimeHeathBrownNorm
import Mathlib.Data.Nat.Squarefree

/-! The true odd squarefree kernel s(m) in the cutoff used by Heath-Brown.
Its square cofactor may share primes with s(m). -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

abbrev Positive := {n:ℕ // 0<n}
abbrev SquarefreePositive := {n:ℕ // Squarefree n}
theorem split_unique {a b x y:ℕ} (sa:Squarefree a) (sb:Squarefree b) (xp:0<x) (yp:0<y)
    (e:x^2*a=y^2*b) : a=b ∧ x=y := by
  have aeq:a=b:=by
    refine Nat.eq_of_factorization_eq sa.ne_zero sb.ne_zero (fun t=>?_)
    have h:=congrArg (fun z:ℕ=>z.factorization t) e
    simp only [Nat.factorization_mul (pow_ne_zero 2 xp.ne') sa.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 yp.ne') sb.ne_zero,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
    have pa:=sa.natFactorization_le_one t;have pb:=sb.natFactorization_le_one t;omega
  subst b
  exact ⟨rfl,(Nat.pow_left_inj (by decide:2≠0)).mp (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero sa.ne_zero) e)⟩

def multiply (z:SquarefreePositive×Positive) : Positive :=
  ⟨z.2.val^2*z.1.val,Nat.mul_pos (pow_pos z.2.2 _) (Nat.pos_of_ne_zero z.1.2.ne_zero)⟩

def kernelEquiv : SquarefreePositive×Positive ≃ Positive := Equiv.ofBijective multiply (by
  constructor
  · intro u v e
    obtain ⟨a,k⟩:=split_unique u.1.2 v.1.2 u.2.2 v.2.2 (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext a) (Subtype.ext k)
  · intro m
    obtain ⟨a,k,_,kp,h,s⟩:=Nat.sq_mul_squarefree_of_pos m.2
    exact ⟨(⟨a,s⟩,⟨k,kp⟩),Subtype.ext h⟩)

def core (m:Positive):ℕ:=(kernelEquiv.symm m).1.val
def multiplier (m:Positive):ℕ:=(kernelEquiv.symm m).2.val
theorem kernel_exact (m:Positive): (multiplier m)^2*core m=m.val:=congrArg Subtype.val (kernelEquiv.apply_symm_apply m)
theorem kernel_squarefree (m:Positive):Squarefree (core m):=(kernelEquiv.symm m).1.2
theorem core_mul {a k:ℕ} (sa:Squarefree a) (hk:0<k):
    core (multiply (⟨a,sa⟩,⟨k,hk⟩))=a ∧ multiplier (multiply (⟨a,sa⟩,⟨k,hk⟩))=k:=by
  have e:=kernelEquiv.symm_apply_apply (⟨a,sa⟩,⟨k,hk⟩)
  exact ⟨congrArg (fun v=>v.1.val) e,congrArg (fun v=>v.2.val) e⟩

theorem kernel_symbol {M:ℕ} (m:Positive) (p:ℕ) (hp:p∈primesOneModFour M) :
    symbol m.val p=if (multiplier m).Coprime p then symbol (core m) p else 0:=by
  letI : NeZero p:=⟨(mem_primes.mp hp).2.1.ne_zero⟩
  rw [←kernel_exact m,symbol,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left]
  by_cases h:(multiplier m).Coprime p
  · have eq : ((multiplier m:ℕ):ℤ).gcd p=1:=by exact (Int.gcd_natCast_natCast ..).trans h.gcd_eq_one
    rw [if_pos h,jacobiSym.sq_one' eq,one_mul];rfl
  · have e:((multiplier m:ℕ):ℤ).gcd p≠1:=by rwa [Int.gcd_natCast_natCast]
    rw [if_neg h,jacobiSym.pow_left,jacobiSym.eq_zero_iff_not_coprime.mpr e];simp

theorem core_fixed {m:Positive} (s:Squarefree m.val): core m=m.val ∧ multiplier m=1:=by
  have h:=core_mul s (by decide:0<1)
  have e:multiply (⟨m.val,s⟩,⟨1,by decide⟩)=m:=Subtype.ext (by simp [multiply])
  rwa [e] at h

theorem quadratic_core_sum {R:Type*} [AddCommMonoid R] [TopologicalSpace R] [T2Space R]
    (f:Positive→R) : (∑'m:Positive,f m)=∑'z:SquarefreePositive×Positive,f (multiply z):=
  (kernelEquiv.tsum_eq f).symm

end QuadraticLargeSieve.HeathBrownDyadic
