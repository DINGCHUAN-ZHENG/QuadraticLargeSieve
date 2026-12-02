import QuadraticLargeSieve.SquarefreeCofactors

/-! Pointwise identification of the density that actually occurs upon
removing non-primitive square cofactors, for every positive modulus. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem sieveDensity_totient {Q:ℕ} (p:0<Q):sieveDensity Q=(Q.totient:ℝ)/Q:=by
  have inv:=@sum_eq_iff_sum_mul_moebius_eq ℝ _ (fun i:ℕ=>(i.totient:ℝ)) (fun i:ℕ=>(i:ℝ))
  have e:=inv.mp (fun n _=>by exact_mod_cast Nat.sum_totient n) Q p
  rw [←Nat.map_div_right_divisors,sum_map] at e
  apply (eq_div_iff (by exact_mod_cast p.ne':(Q:ℝ)≠0)).mpr
  unfold sieveDensity;rw [sum_mul,←e];apply sum_congr rfl;intro d hd
  have dv:=Nat.dvd_of_mem_divisors hd
  have ep:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_mem_divisors hd
  change (μ d:ℝ)/d*Q=(μ d:ℝ)*(Q/d:ℕ)
  rw [Nat.cast_div dv (by exact_mod_cast ep.ne')]
  ring

theorem sieveDensity_coprime {Q d:ℕ} (q:0<Q) (dp:0<d) (cp:Q.Coprime d):
    sieveDensity (Q*d)=sieveDensity Q*((d.totient:ℝ)/d):=by
  rw [sieveDensity_totient (Nat.mul_pos q dp),sieveDensity_totient q,Nat.totient_mul cp]
  push_cast;ring

end QuadraticLargeSieve.HeathBrownDyadic
