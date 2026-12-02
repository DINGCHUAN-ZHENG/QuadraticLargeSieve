import QuadraticLargeSieve.PrimeHBGramDivisors

/-! Dividing out the common Möbius divisor and the appropriate part of
the fixed divisor contracts the actual supported denominator window. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

theorem strip_dvd {d h:ℕ} {u:ℕ×ℕ} (hu:u∈factors d) {P Q:Finset ℕ} {n m:ℕ}
    (hn:n∈strip P d u.1 h) (hm:m∈strip Q d u.2 h):
    h*u.1∣n ∧ h*u.2∣m:=by
  obtain ⟨anti,co⟩:=mem_filter.mp hu
  have prod:= (Nat.mem_divisorsAntidiagonal.mp anti).1
  have a:u.1∣d:=prod ▸ dvd_mul_right _ _
  have b:u.2∣d:=prod ▸ dvd_mul_left _ _
  obtain ⟨_,eqn,h1⟩:=mem_filter.mp hn
  obtain ⟨_,eqm,h2⟩:=mem_filter.mp hm
  have c1:h.Coprime u.1:=by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_coprimes co (Nat.gcd_dvd_right ..)
    rw [←eqm];exact Nat.dvd_gcd ((Nat.gcd_dvd_right ..).trans a) ((Nat.gcd_dvd_left ..).trans h2)
  have c2:h.Coprime u.2:=by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_coprimes co.symm (Nat.gcd_dvd_right ..)
    rw [←eqn];exact Nat.dvd_gcd ((Nat.gcd_dvd_right ..).trans b) ((Nat.gcd_dvd_left ..).trans h1)
  exact ⟨c1.mul_dvd_of_dvd_of_dvd h1 (eqn ▸ Nat.gcd_dvd_right ..),
    c2.mul_dvd_of_dvd_of_dvd h2 (eqm ▸ Nat.gcd_dvd_right ..)⟩

def quotientSet (P:Finset ℕ) (k:ℕ):Finset ℕ:=P.image (fun n=>n/k)

theorem quotient_sum {R:Type*} [AddCommMonoid R] (P:Finset ℕ) (k:ℕ) (all:∀n∈P,k∣n) (f:ℕ→R):
    (∑n∈P,f n)=∑j∈quotientSet P k,f (k*j):=by
  apply sum_bij' (fun (n:ℕ) _=>n/k) (fun (j:ℕ) _=>k*j)
  · intro n hn;exact mem_image_of_mem _ hn
  · intro j hj;obtain ⟨n,hn,rfl⟩:=mem_image.mp hj
    simpa [Nat.mul_div_cancel' (all n hn)] using hn
  · intro n hn;exact Nat.mul_div_cancel' (all n hn)
  · intro j hj;obtain ⟨n,hn,rfl⟩:=mem_image.mp hj;rw [Nat.mul_div_cancel' (all n hn)]
  · intro n hn;rw [Nat.mul_div_cancel' (all n hn)]

theorem quotient_energy (P:Finset ℕ) (k:ℕ) (all:∀n∈P,k∣n) (a:ℕ→ℂ):
    normSq (quotientSet P k) (fun n=>a (k*n))=normSq P a:=(quotient_sum P k all (fun n=>‖a n‖^2)).symm

theorem quotient_block {P:Finset ℕ} {N k:ℕ} (orig:P⊆block N) (all:∀n∈P,k∣n)
    (j:ℕ) (mem:j∈quotientSet P k):Odd j ∧ Squarefree j ∧ N<k*j ∧ k*j≤2*N:=by
  obtain ⟨n,hn,rfl⟩:=mem_image.mp mem
  obtain ⟨lo,hi,odd,sf⟩:=block_mem_exact.mp (orig hn)
  have back:=Nat.mul_div_cancel' (all n hn)
  have div:n/k∣n:=⟨k,by simpa [mul_comm] using back.symm⟩
  exact ⟨odd.of_dvd_nat div,sf.squarefree_of_dvd div,back.symm ▸ lo,back.symm ▸ hi⟩

end QuadraticLargeSieve.HeathBrownDyadic.Separate
