import QuadraticLargeSieve.PrimeHBPairRemainder
/-! Ramified divisors in the primal square-cofactor weight split between
the common column factor and the genuine primitive modulus. -/
noncomputable section
open Finset Function ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows

theorem coprime_divisor_sum {R:Type*} [AddCommMonoid R] {d Q:ℕ} (dp:d≠0) (qp:Q≠0)
    (co:d.Coprime Q) (f:ℕ→R):
    ∑h∈(Q*d).divisors,f h=∑g∈d.divisors,∑h∈Q.divisors,f (g*h):=by
  classical
  rw [←sum_product']
  refine sum_bij' (fun x _=>(x.gcd d,x.gcd Q)) (fun y _=>y.1*y.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx;exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,dp⟩,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,qp⟩⟩
  · intro y hy;obtain ⟨l,r⟩:=mem_product.mp hy
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors l) (Nat.dvd_of_mem_divisors r)).trans (by rw [mul_comm]),mul_ne_zero qp dp⟩
  · intro n hn;apply (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime co).mpr
    simpa only [mul_comm d Q] using Nat.dvd_of_mem_divisors hn
  · rintro ⟨g,h⟩ mem;obtain ⟨l,r⟩:=mem_product.mp mem
    have gd:g∣d:=Nat.dvd_of_mem_divisors l
    have hq:h∣Q:=Nat.dvd_of_mem_divisors r
    apply Prod.ext
    · change (g*h).gcd d=g;rw [mul_comm];exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.of_dvd_left hq co.symm) gd
    · exact Nat.gcd_mul_of_coprime_of_dvd (Nat.Coprime.of_dvd_left gd co) hq
  · intro x hx;congr 1;apply ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime co).mpr _).symm
    simpa only [mul_comm d Q] using Nat.dvd_of_mem_divisors hx

theorem kernelError_split {d Q:ℕ} (dp:d≠0) (qp:Q≠0) (co:d.Coprime Q) (r:ℝ):
    kernelError (Q*d) r=∑g∈d.divisors,(μ g:ℝ)*∑h∈Q.divisors,
      (μ h:ℝ)*(Quartic.rawR (Real.log (r*(g*h:ℕ)))).re:=by
  unfold kernelError;rw [coprime_divisor_sum dp qp co]
  apply sum_congr rfl;intro g hg;rw [mul_sum];apply sum_congr rfl;intro h hh
  have c:g.Coprime h:=Nat.Coprime.of_dvd (Nat.dvd_of_mem_divisors hg) (Nat.dvd_of_mem_divisors hh) co
  rw [isMultiplicative_moebius.map_mul_of_coprime c,Int.cast_mul,mul_assoc]

end QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows
