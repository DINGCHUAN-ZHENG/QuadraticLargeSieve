import QuadraticLargeSieve.PrimeHBLeadingCutoff

/-! Exact squarefree support of the common-divisor main-term difference.
The square multiplier always divides the original common divisor. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading

theorem squarefree_product {a b:ℕ} (sa:Squarefree a) (sb:Squarefree b):
    ∃s r:ℕ,s∣a ∧ 0<s ∧ Squarefree r ∧ s^2*r=a*b := by
  let s:=a.gcd b
  have sp:0<s:=Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero sa.ne_zero)
  have da:s∣a:=Nat.gcd_dvd_left ..;have db:s∣b:=Nat.gcd_dvd_right ..
  have E:=Nat.mul_div_cancel' da;have B:=Nat.mul_div_cancel' db
  refine ⟨s,(a/s)*(b/s),da,sp,Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_div_gcd_div_gcd sp,
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd da) sa,Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd db) sb⟩,?_⟩
  calc
    _=(s*(a/s))*(s*(b/s)):=by ring
    _=_:=by rw [E,B]

theorem split_support {D K w:ℕ} (sf:Squarefree D) (h:gap D K w≠0):
    ∃s∈D.divisors,∃r:ℕ,Squarefree r ∧ s^2*r=w ∧ K<s^2*r ∧ s^2*r≤D^2*K := by
  obtain ⟨lo,hi⟩:=high_support sf h
  suffices ∃s∈D.divisors,∃r:ℕ,Squarefree r ∧ s^2*r=w by
    obtain ⟨s,hs,r,hr,eq⟩:=this;exact ⟨s,hs,r,hr,eq,eq ▸ lo,eq ▸ hi⟩
  by_cases a:coef 1 D 1 K w=0
  · have b:coef 2 D D K w≠0:=fun z=>h (by simp [gap,a,z])
    obtain ⟨s,hs,div,_,hr,_⟩:=term_exists b
    exact ⟨s,hs,_,hr,Nat.mul_div_cancel' div⟩
  · obtain ⟨e,he,div,_,sq,_⟩:=term_exists a
    simp only [pow_one] at div sq
    have de:=Nat.dvd_of_mem_divisors he
    obtain ⟨s,r,ds,_,sr,eq⟩:=squarefree_product (Squarefree.squarefree_of_dvd de sf) sq
    exact ⟨s,Nat.mem_divisors.mpr ⟨ds.trans de,sf.ne_zero⟩,r,sr,eq.trans (Nat.mul_div_cancel' div)⟩

theorem multiplier_dvd {D K:ℕ} (sf:Squarefree D) (w:Positive) (h:gap D K w.val≠0) :
    multiplier w∣D := by
  obtain ⟨s,hs,r,sr,eq,_,_⟩:=split_support sf h
  obtain ⟨_,idx⟩:=split_unique (kernel_squarefree w) sr (kernelEquiv.symm w).2.2
    (Nat.pos_of_mem_divisors hs) ((kernel_exact w).trans eq.symm)
  change multiplier w=s at idx
  rw [idx];exact Nat.dvd_of_mem_divisors hs

end QuadraticLargeSieve.HeathBrownDyadic.Leading
