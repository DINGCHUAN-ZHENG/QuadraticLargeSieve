import QuadraticLargeSieve.PrimeHBLargeGCDMobius

/-! The full divisor-square multiplicity costs an arbitrary power on the
actual squarefree columns. Small prime factors occur at most once. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

theorem tau_square (n:ℕ) (sf:Squarefree n) : τ n^2=∏_p∈n.primeFactors,(4:ℝ):=by
  have eq : n.divisors.card=2^n.primeFactors.card:=by
    rw [Nat.card_divisors sf.ne_zero]
    apply prod_eq_pow_card;intro p hp
    rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  unfold τ;rw [eq,Finset.prod_const,Nat.cast_pow,←pow_mul, mul_comm, pow_mul];norm_num

theorem divisor_power {ε:ℝ} (ep:0<ε):∃A:ℝ,0<A ∧ ∀n:ℕ,Squarefree n→τ n^2≤A*(n:ℝ)^ε := by
  obtain ⟨P,hp⟩:=exists_nat_gt ((4:ℝ)^ε⁻¹)
  refine ⟨(4:ℝ)^P,by positivity,?_⟩
  intro n sf
  let sm:=n.primeFactors.filter (fun p=>p<P)
  let big:=n.primeFactors.filter (fun p=>¬p<P)
  have union: sm∪big=n.primeFactors := filter_union_filter_not_eq _ _
  have disj: Disjoint sm big := disjoint_filter_filter_not ..
  have smallCard : sm.card≤P := by
    calc _≤(range P).card:=card_le_card (fun p h=>mem_range.mpr (mem_filter.mp h).2)
         _=_:=card_range _
  have bound (p:ℕ) (inBig:p∈big): (4:ℝ)≤(p:ℝ)^ε := by
    have lo:P≤p:=le_of_not_gt (mem_filter.mp inBig).2
    have le:(4:ℝ)^ε⁻¹ ≤ p := le_trans hp.le (by exact_mod_cast lo)
    simpa only [Real.rpow_inv_rpow (by norm_num:0≤(4:ℝ)) ep.ne'] using
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) le ep.le
  have prodBound : (∏_p∈big,(4:ℝ)) ≤ ∏p∈n.primeFactors,(p:ℝ)^ε := by
    have h1 : (∏ _p ∈ big, (4:ℝ)) ≤ ∏ p ∈ big, (p:ℝ)^ε := by
      gcongr with p hp; exact bound p hp
    apply h1.trans
    rw [←union,prod_union disj]
    apply le_mul_of_one_le_left (prod_nonneg (fun _ _=>by positivity))
    rw [show (1:ℝ)=(∏_p∈sm,(1:ℝ)) by simp]
    gcongr with p hp
    apply Real.one_le_rpow _ ep.le
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
  have E:(∏p∈n.primeFactors,(p:ℝ)^ε)=(n:ℝ)^ε:=by
    rw [Real.finsetProd_rpow _ _ (fun p hp=>Nat.cast_nonneg p),←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sf]
  rw [tau_square n sf,←union,Finset.prod_union disj,Finset.prod_const,←E]
  gcongr <;> norm_num

end QuadraticLargeSieve.HeathBrownDyadic.Wide
