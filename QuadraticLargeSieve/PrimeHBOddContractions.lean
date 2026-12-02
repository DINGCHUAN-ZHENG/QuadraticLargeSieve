import QuadraticLargeSieve.PrimeHBAllRowContractions

/-! Reindexing the genuinely even squarefree rows into odd rows twists both
columns by 2. The reciprocal and direct arguments scale in opposite directions. -/
noncomputable section
open Finset Function ComplexConjugate ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical
open PrimitiveRows Separate.Windows

theorem contraction_split (K:ℕ) (P Q:Finset ℕ) (a v:ℕ→ℂ) (t:ℕ→ℕ→ℕ→ℝ)
    (c:ℕ→Prop) [DecidablePred c] (pn:∀i∈P,i≠0) (qn:∀j∈Q,j≠0):
    contraction P Q ((cores K).filter c) a v t=
      contraction P Q ((oddSquarefree K).filter c) a v t+
      contraction P Q ((oddSquarefree (K/2)).filter (fun b=>c (2*b)))
        (twistColumn 2 a) (twistColumn 2 v) (fun i j b=>t i j (2*b)):=by
  simp only [contraction,gram,←sum_add_distrib]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  by_cases cp:i.Coprime j
  · simp only [if_pos cp,sum_filter]
    rw [all_squarefree_rows]
    apply congrArg₂ (·+·) rfl
    apply sum_congr rfl;intro b _
    by_cases keep:c (2*b)
    · simp only [if_pos keep,symbol_dilation (pn i hi) (qn j hj),twistColumn];ring
    · simp only [if_neg keep]
  · simp only [if_neg cp,add_zero]

theorem twice_coprime {d:ℕ} (od:Odd d) (b:ℕ):(2*b).Coprime d ↔ b.Coprime d:=by
  have two:Nat.Coprime 2 d:=Nat.prime_two.coprime_iff_not_dvd.mpr (fun v=>(Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr v))
  rw [Nat.coprime_mul_iff_left];exact ⟨And.right,fun h=>⟨two,h⟩⟩

theorem twist_halfColumn (s:ℕ) (a:ℕ→ℂ):twistColumn s (halfColumn a)=halfColumn (twistColumn s a):=by
  funext i;unfold twistColumn halfColumn;ring

theorem dualArgument_two (M:ℝ) (e i j b:ℕ):dualArgument M e i j (2*b)=dualArgument (2*M) e i j b:=by
  unfold dualArgument;push_cast;congr 1;ring

theorem directArgument_two (M:ℝ) (g b:ℕ):directArgument M g (2*b)=directArgument (M/2) g b:=by
  unfold directArgument;push_cast;rw [div_div_eq_mul_div];ring_nf

theorem dual_odd_window {d:ℕ} {M:ℝ} (mp:0<M) (K:ℕ) (P Q:Finset ℕ) (a:ℕ→ℂ)
    (pn:∀i∈P,i≠0) (qn:∀j∈Q,j≠0):
    windowForm P Q d a (fun q=>dualError d q M K)=
      (∑e∈d.divisors,((μ e:ℂ)*(M:ℂ)/e)*(
        contraction P Q (oddSquarefree K)
          (halfColumn (twistColumn e (firstCol a d))) (halfColumn (twistColumn e (lastCol a d))) (dualArgument M e)+
        contraction P Q (oddSquarefree (K/2))
          (halfColumn (twistColumn 2 (twistColumn e (firstCol a d))))
          (halfColumn (twistColumn 2 (twistColumn e (lastCol a d)))) (dualArgument (2*M) e))).re:=by
  rw [dual_window mp K P Q a pn qn]
  apply congrArg Complex.re; apply sum_congr rfl; intro e _
  apply congrArg (fun z:ℂ=>((μ e:ℂ)*(M:ℂ)/e)*z)
  simpa only [Finset.filter_true,twist_halfColumn,dualArgument_two] using
    contraction_split K P Q (halfColumn (twistColumn e (firstCol a d)))
      (halfColumn (twistColumn e (lastCol a d))) (dualArgument M e) (fun _=>True) pn qn

theorem direct_odd_window {d:ℕ} (dp:d≠0) (od:Odd d) (M:ℝ) (K:ℕ) (P Q:Finset ℕ) (a:ℕ→ℂ)
    (pn:∀i∈P,i≠0 ∧ d.Coprime i) (qn:∀j∈Q,j≠0 ∧ d.Coprime j):
    windowForm P Q d a (fun q=>directError d q M K)=
      (∑g∈d.divisors,(μ g:ℂ)*(
        contraction P Q ((oddSquarefree K).filter (·.Coprime d))
          (firstCol a d) (lastCol a d) (fun _ _ b=>directArgument M g b)+
        contraction P Q ((oddSquarefree (K/2)).filter (·.Coprime d))
          (twistColumn 2 (firstCol a d)) (twistColumn 2 (lastCol a d)) (fun _ _ b=>directArgument (M/2) g b))).re:=by
  rw [direct_window dp M K P Q a pn qn]
  apply congrArg Complex.re; apply sum_congr rfl; intro g _
  apply congrArg (fun z:ℂ=>(μ g:ℂ)*z)
  simpa only [twice_coprime od,directArgument_two] using contraction_split K P Q (firstCol a d) (lastCol a d)
    (fun _ _ b=>directArgument M g b) (·.Coprime d) (fun i hi=>(pn i hi).1) (fun j hj=>(qn j hj).1)

end QuadraticLargeSieve.HeathBrownDyadic.Physical
