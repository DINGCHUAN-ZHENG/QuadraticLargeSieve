import QuadraticLargeSieve.PrimeHBGramContraction
import QuadraticLargeSieve.PrimeHBLargeGCDDivisors

/-! Summing the two Hilbert masses across the Möbius divisor and the
two dyadic factor sets costs only divisor multiplicity and the geometric
mean of the cardinalities of the two factor ranges. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

def mass (P:Finset ℕ) (a:ℕ→ℂ) (h i:ℕ):ℝ:=
  ∑n∈P,if h∣n ∧ i∣n then ‖a n‖^2 else 0

theorem mass_nonnegative (P:Finset ℕ) (a:ℕ→ℂ) (h i:ℕ):0≤mass P a h i:=
  sum_nonneg (fun _ _=>ite_nonneg (sq_nonneg _) le_rfl)

theorem strip_mass (P:Finset ℕ) (a:ℕ→ℂ) (d i h:ℕ):normSq (strip P d i h) a≤mass P a h i:=by
  simp only [normSq,strip,mass,sum_filter]
  apply sum_le_sum;intro n _;split_ifs with e f f
  · rfl
  · exact False.elim (f ⟨e.2,e.1 ▸ Nat.gcd_dvd_right ..⟩)
  · exact sq_nonneg _
  · rfl

theorem sum_mass (H J P:Finset ℕ) (a:ℕ→ℂ) (pn:∀n∈P,n≠0):
    (∑h∈H,∑i∈J,mass P a h i)≤∑n∈P,Wide.τ n^2*‖a n‖^2:=by
  classical
  unfold mass;simp_rw [sum_comm (s:=J) (t:=P)];rw [sum_comm (s:=H) (t:=P)]
  apply sum_le_sum;intro n hn
  have bound (S:Finset ℕ):(S.filter (·∣n)).card≤n.divisors.card:=
    card_le_card (fun q h=>Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,pn n hn⟩)
  simp only [ite_and,←ite_sum_zero,←sum_filter,sum_const,nsmul_eq_mul]
  calc _≤(n.divisors.card:ℝ)*(n.divisors.card*‖a n‖^2):=mul_le_mul (by exact_mod_cast bound H)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast bound J) (sq_nonneg _)) (by positivity) (by positivity)
       _=_:=by unfold Wide.τ;ring

theorem total_mass (H J K P Q:Finset ℕ) (a c:ℕ→ℂ) (pn:∀n∈P,n≠0) (qn:∀n∈Q,n≠0):
    (∑h∈H,∑i∈J,∑j∈K,Real.sqrt (mass P a h i)*Real.sqrt (mass Q c h j))≤
      Real.sqrt ((K.card:ℝ)*(∑n∈P,Wide.τ n^2*‖a n‖^2))*
      Real.sqrt ((J.card:ℝ)*(∑n∈Q,Wide.τ n^2*‖c n‖^2)):=by
  classical
  let S:=H×ˢ(J×ˢK)
  let u (t:ℕ×(ℕ×ℕ)):=Real.sqrt (mass P a t.1 t.2.1)
  let v (t:ℕ×(ℕ×ℕ)):=Real.sqrt (mass Q c t.1 t.2.2)
  have C:=Real.sum_mul_le_sqrt_mul_sqrt S u v
  simp only [S,u,v,sum_product,Real.sq_sqrt (mass_nonnegative ..)] at C
  apply C.trans;apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · apply Real.sqrt_le_sqrt
    simp only [sum_const,nsmul_eq_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_mass H J P a pn) (Nat.cast_nonneg _)
  · apply Real.sqrt_le_sqrt
    simp only [sum_const,nsmul_eq_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_mass H K Q c qn) (Nat.cast_nonneg _)

theorem squarefree_mass {ε:ℝ} (ep:0<ε):∃A:ℝ,0<A ∧ ∀N:ℕ,∀P⊆block N,∀a:ℕ→ℂ,
    (∑n∈P,Wide.τ n^2*‖a n‖^2)≤A*(2*(N:ℝ))^ε*normSq P a:=by
  obtain ⟨A,pa,all⟩:=Wide.divisor_power ep
  refine ⟨A,pa,?_⟩;intro N P sub a;rw [normSq,mul_sum]
  apply sum_le_sum;intro n hn;obtain ⟨_,le,_,sf⟩:=block_mem_exact.mp (sub hn)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (all n sf).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
    (by exact_mod_cast le) ep.le) pa.le)

end QuadraticLargeSieve.HeathBrownDyadic.Separate
