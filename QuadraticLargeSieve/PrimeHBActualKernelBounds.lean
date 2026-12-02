import QuadraticLargeSieve.PrimeHBKernelMajorants

/-! The arithmetic norms in equations (19) and (21) are the suprema of
the actual dyadic Jacobi matrices. Bounding both by the transposed
growth inequality contributes a single scale loss, after square roots. -/
noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic
open Real

theorem reciprocal_growth {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀b k:ℕ,0<b→0<k→∀Z:ℝ,(b:ℝ)*k≤Z →
      B b k ≤ C*Z^ε*((b:ℝ)^ξ+k) := by
  obtain ⟨C,pos,h⟩:=grow ε ep
  refine ⟨2*C,by positivity,?_⟩
  intro b k pb pk Z z
  have a:=h k b pk pb
  have scale : ((k:ℝ)*b)^ε≤Z^ε:=Real.rpow_le_rpow (by positivity) (by simpa [mul_comm] using z) ep.le
  calc B b k ≤ 2*(C*((k:ℝ)*b)^ε*((k:ℝ)+(b:ℝ)^ξ)) :=
         (B_symmetry b k).trans (mul_le_mul_of_nonneg_left a (by norm_num))
       _ ≤ 2*(C*Z^ε*((k:ℝ)+(b:ℝ)^ξ)) := by gcongr
       _ = _ := by ring

theorem actual_gram_majorant {b k l:ℕ} {L u n e f:ℝ} (s:0≤L)
    (h1:B b k≤L*(u^2+(n*e)^2)) (h2:B b l≤L*(u^2+(n*f)^2)) :
    √(B b k)*√(B b l) ≤ L*√(u^2+(n*e)^2)*√(u^2+(n*f)^2) := by
  have t:=mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul s,Real.sqrt_mul s] at t
  convert t using 1
  nlinarith only [mul_left_comm (√L) (√(u^2+(n*e)^2)) (√L),
    Real.sq_sqrt s,show (√L)^2*(√(u^2+(n*e)^2)*√(u^2+(n*f)^2))=
      L*(√(u^2+(n*e)^2)*√(u^2+(n*f)^2)) by rw [Real.sq_sqrt s]]

/-- Uniform equation (20). Right indices need only be bounded by the specified
lengths, so dyadic subdivision and rounding require no equality of endpoints. -/
theorem actual_gram_growth {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b k l:ℕ},0<b→0<k→0<l→∀{Z u n e f:ℝ},
      (b:ℝ)*k≤Z → (b:ℝ)*l≤Z → (b:ℝ)^ξ≤u^2 →
      (k:ℝ)≤(n*e)^2 → (l:ℝ)≤(n*f)^2 →
      √(B b k)*√(B b l)≤(C*Z^ε)*√(u^2+(n*e)^2)*√(u^2+(n*f)^2) := by
  obtain ⟨C,pos,h⟩:=reciprocal_growth grow ep
  refine ⟨C,pos,?_⟩
  intro b k l hb hk hl Z u n e f kz lz ub ke lf
  have z:0≤Z:=(by positivity:0≤(b:ℝ)*k).trans kz
  have s:0≤C*Z^ε:=by positivity
  apply actual_gram_majorant s
  · exact (h b k hb hk Z kz).trans (mul_le_mul_of_nonneg_left (add_le_add ub ke) s)
  · exact (h b l hb hl Z lz).trans (mul_le_mul_of_nonneg_left (add_le_add ub lf) s)

theorem actual_poisson_errors {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b k l:ℕ},0<b→0<k→0<l→∀{Z u n e f w U V:ℝ},
      (b:ℝ)*k≤Z → (b:ℝ)*l≤Z → (b:ℝ)^ξ≤u^2 →
      (k:ℝ)≤(n*e)^2 → (l:ℝ)≤(n*f)^2 →
      0≤U → 0≤V → 0<n → 0≤u → 0<e → 0<f → 1≤w → e≤w → f≤w →
      min (V/(n^2*e*f)) (U*e*f)*√(B b k)*√(B b l) ≤
        C*Z^ε * (3*w^2*(U*u^2+V)) := by
  obtain ⟨C,pos,G⟩:=actual_gram_growth grow ep
  refine ⟨C,pos,?_⟩
  intro b k l hb hk hl Z u n e f w U V kz lz ub ke lf U0 V0 n0 u0 e0 f0 w1 ew fw
  have z:0≤Z:=(by positivity:0≤(b:ℝ)*k).trans kz
  have S:=G hb hk hl kz lz ub ke lf
  have P:=poisson_majorant U0 V0 n0 u0 e0 f0 w1 ew fw
  dsimp only at P
  let T:=min (V/(n^2*e*f)) (U*e*f)
  have t:0≤T:=le_min (by positivity) (by positivity)
  have H:=mul_le_mul_of_nonneg_left S t
  have J:=mul_le_mul_of_nonneg_left P (by positivity:0≤C*Z^ε)
  change T*√(B b k)*√(B b l) ≤ _
  nlinarith only [H,J]

theorem actual_reciprocal_errors {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b k l:ℕ},0<b→0<k→0<l→∀{Z u n e f w D U:ℝ},
      (b:ℝ)*k≤Z → (b:ℝ)*l≤Z → (b:ℝ)^ξ≤u^2 →
      (k:ℝ)≤(n*e)^2 → (l:ℝ)≤(n*f)^2 →
      0≤U → 0≤n → 0≤u → 0≤e → 0≤f → 1≤w → e≤w → f≤w →
      1≤D → U*(e*f)^2≤D →
      (U*e*f)*√(B b k)*√(B b l) ≤ C*Z^ε*(3*w^2*(U*u^2+D*n^2)) := by
  obtain ⟨C,pos,G⟩:=actual_gram_growth grow ep
  refine ⟨C,pos,?_⟩
  intro b k l hb hk hl Z u n e f w D U kz lz ub ke lf U0 n0 u0 e0 f0 w1 ew fw dd prod
  have z:0≤Z:=(by positivity:0≤(b:ℝ)*k).trans kz
  have S:=G hb hk hl kz lz ub ke lf
  have P:=reciprocal_majorant U0 n0 u0 e0 f0 w1 ew fw dd prod
  have H:=mul_le_mul_of_nonneg_left S (by positivity:0≤U*e*f)
  have J:=mul_le_mul_of_nonneg_left P (by positivity:0≤C*Z^ε)
  nlinarith only [H,J]

end QuadraticLargeSieve.HeathBrownDyadic
