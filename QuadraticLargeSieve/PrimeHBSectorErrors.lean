import QuadraticLargeSieve.PrimeHBActualKernelBounds

/-! Concrete versions of Heath-Brown (19), (21) and the norm in Lemma 5.
The divisor lengths are real and need not be integers. -/
noncomputable section
open Real
namespace QuadraticLargeSieve.HeathBrownDyadic

private theorem margin {b M ξ:ℝ} (bp:0<b) (mp:0≤M) :
    (√M /√b)*(√(b^ξ))^2 = √M*b^(ξ-1/2) := by
  rw [Real.sq_sqrt (by positivity),Real.sqrt_eq_rpow (x:=b),Real.rpow_sub bp]
  ring

private theorem ceil_energy {N d:ℝ} (np:0≤N) (dp:0<d) :
    (√N*(1/√d))^2=N/d := by
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt np,Real.sq_sqrt dp.le];ring

private theorem poisson_min {M N b d e:ℝ} (m:0<M) (n:0<N) (B:0<b) (d0:0<d) (e0:0<e) :
    M/N*√(d*e)*min 1 (N/√(M*b)/(d*e)) =
    min (M/((√N)^2*(1/√d)*(1/√e))) ((√M/√b)*(1/√d)*(1/√e)) := by
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one,Real.sqrt_mul d0.le,Real.sqrt_mul m.le,Real.sq_sqrt n.le]
  congr 1
  · field_simp
  · have p:=Real.sq_sqrt m.le;have q:=Real.sq_sqrt d0.le;have r:=Real.sq_sqrt e0.le
    have mm:√M≠0:=ne_of_gt (Real.sqrt_pos.mpr m)
    have bb:√b≠0:=ne_of_gt (Real.sqrt_pos.mpr B)
    have dd:√d≠0:=ne_of_gt (Real.sqrt_pos.mpr d0)
    have ee:√e≠0:=ne_of_gt (Real.sqrt_pos.mpr e0)
    field_simp [mm,bb,dd,ee]
    ring_nf
    simp only [p,q,r]

theorem equation_nineteen {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b k l:ℕ},0<b→0<k→0<l→∀{Z M N d e w:ℝ},
      (b:ℝ)*k≤Z → (b:ℝ)*l≤Z → (k:ℝ)≤N/d → (l:ℝ)≤N/e →
      0<M → 0<N → 0<d → 0<e → 1≤w → 1/√d≤w → 1/√e≤w →
      M/N*√(d*e)*min 1 (N/√(M*(b:ℝ))/(d*e))*√(B b k)*√(B b l) ≤
        C*Z^ε *(3*w^2*(√M*(b:ℝ)^(ξ-1/2)+M)) := by
  obtain ⟨C,c,bound⟩:=actual_poisson_errors grow ep
  refine ⟨C,c,?_⟩
  intro b k l bpos kpos lpos Z M N d e w kz lz kb lb mp np dp ep w1 wd we
  have bp:0<(b:ℝ):=by exact_mod_cast bpos
  let u:=√((b:ℝ)^ξ)
  have ub:u^2=(b:ℝ)^ξ:=Real.sq_sqrt (by positivity)
  have q:=bound bpos kpos lpos kz lz ub.ge (kb.trans_eq (ceil_energy np.le dp).symm)
    (lb.trans_eq (ceil_energy np.le ep).symm) (by positivity:0≤√M/√(b:ℝ)) mp.le
    (Real.sqrt_pos.mpr np) (Real.sqrt_nonneg _) (by positivity) (by positivity) w1 wd we
  rw [poisson_min mp np bp dp ep]
  exact q.trans_eq (by rw [show (√M/√(b:ℝ))*u^2=√M*(b:ℝ)^(ξ-1/2) from margin bp mp.le])

theorem equation_twentyone {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b k l:ℕ},0<b→0<k→0<l→∀{Z M N d e w D:ℝ},
      (b:ℝ)*k≤Z → (b:ℝ)*l≤Z → (k:ℝ)≤N/d → (l:ℝ)≤N/e →
      0<M → 0<N → 0<d → 0<e → 1≤w → 1/√d≤w → 1/√e≤w →
      1≤D → √M/√(b:ℝ) ≤ D*(d*e) →
      √(M/((b:ℝ)*d*e))*√(B b k)*√(B b l) ≤
        C*Z^ε *(3*w^2*(√M*(b:ℝ)^(ξ-1/2)+D*N)) := by
  obtain ⟨C,c,bound⟩:=actual_reciprocal_errors grow ep
  refine ⟨C,c,?_⟩
  intro b k l bpos kpos lpos Z M N d e w D kz lz kb lb mp np dp ep w1 wd we D1 scale
  have bp:0<(b:ℝ):=by exact_mod_cast bpos
  let u:=√((b:ℝ)^ξ)
  have ub:u^2=(b:ℝ)^ξ:=Real.sq_sqrt (by positivity)
  have dd:√M/√(b:ℝ)*(1/√d*(1/√e))^2 ≤ D := by
    rw [mul_pow,div_pow,div_pow,Real.sq_sqrt dp.le,Real.sq_sqrt ep.le,one_pow]
    rw [show √M/√(b:ℝ)*(1/d*(1/e))=(√M/√(b:ℝ))/(d*e) by ring]
    exact (div_le_iff₀ (mul_pos dp ep)).mpr scale
  have q:=bound bpos kpos lpos kz lz ub.ge (kb.trans_eq (ceil_energy np.le dp).symm)
    (lb.trans_eq (ceil_energy np.le ep).symm) (by positivity:0≤√M/√(b:ℝ)) (Real.sqrt_nonneg N)
    (Real.sqrt_nonneg _) (by positivity) (by positivity) w1 wd we D1 dd
  have eq:√(M/((b:ℝ)*d*e))=(√M/√(b:ℝ))*(1/√d)*(1/√e):=by
    rw [Real.sqrt_div mp.le,Real.sqrt_mul (mul_nonneg bp.le dp.le),Real.sqrt_mul bp.le];ring
  rw [eq]
  exact q.trans_eq (by rw [show (√M/√(b:ℝ))*u^2=√M*(b:ℝ)^(ξ-1/2) from margin bp mp.le,Real.sq_sqrt np.le])

/-- Exact dual-error majorant for a Gaussian nonvanishing at zero.
The min uses both the uniform quartic discrepancy and its reciprocal-scale
bound, so no lower restriction on the product of divisor lengths is needed. -/
theorem gaussian_reciprocal_error {ξ ε:ℝ} (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b k l:ℕ},0<b→0<k→0<l→∀{Z M N d e w:ℝ},
      (b:ℝ)*k≤Z → (b:ℝ)*l≤Z → (k:ℝ)≤N/d → (l:ℝ)≤N/e →
      0<M → 0<N → 0<d → 0<e → 1≤w → 1/√d≤w → 1/√e≤w →
      min (√(d*e)) (√(M/((b:ℝ)*d*e)))*√(B b k)*√(B b l) ≤
        C*Z^ε *(3*w^2*(√M*(b:ℝ)^(ξ-1/2)+N)) := by
  obtain ⟨C,c,bound⟩:=actual_poisson_errors grow ep
  refine ⟨C,c,?_⟩
  intro b k l bpos kpos lpos Z M N d e w kz lz kb lb mp np dp ep w1 wd we
  have bp:0<(b:ℝ):=by exact_mod_cast bpos
  let u:=√((b:ℝ)^ξ)
  have ub:u^2=(b:ℝ)^ξ:=Real.sq_sqrt (by positivity)
  have q:=bound bpos kpos lpos kz lz ub.ge (kb.trans_eq (ceil_energy np.le dp).symm)
    (lb.trans_eq (ceil_energy np.le ep).symm) (by positivity:0≤√M/√(b:ℝ)) np.le
    (Real.sqrt_pos.mpr np) (Real.sqrt_nonneg _) (by positivity) (by positivity) w1 wd we
  have h1 : N/((√N)^2*(1/√d)*(1/√e))=√(d*e):=by
    rw [Real.sq_sqrt np.le,Real.sqrt_mul dp.le]
    field_simp
  have h2 : √M/√(b:ℝ)*(1/√d)*(1/√e)=√(M/((b:ℝ)*d*e)):=by
    rw [Real.sqrt_div mp.le,Real.sqrt_mul (mul_nonneg bp.le dp.le),Real.sqrt_mul bp.le];ring
  rw [h1,h2] at q
  exact q.trans_eq (by rw [show (√M/√(b:ℝ))*u^2=√M*(b:ℝ)^(ξ-1/2) from margin bp mp.le])

theorem main_term_norm {ξ ε:ℝ} (lo:0≤ξ) (hi:ξ≤2) (grow:Growth ξ) (ep:0<ε) :
    ∃C:ℝ,0<C ∧ ∀{b n:ℕ},0<b→0<n→∀{M N K Δ L Z:ℝ},0<M→0<N→0<K→1≤Δ→1≤L→
      (b:ℝ)*n≤Z → (b:ℝ)≤K*Δ^2*L → (n:ℝ)≤N*L →
      √M/√K*B b n ≤ C*Z^ε*Δ^4*L^2*(√M*K^(ξ-1/2)+√M*N/√K) := by
  obtain ⟨C,c,h⟩:=reciprocal_growth grow ep
  refine ⟨C,c,?_⟩
  intro b n bp np M N K Δ L Z mp npos kp d1 l1 nz bl nl
  have dp:0<Δ:=by linarith
  have lp:0<L:=by linarith
  have z:0≤Z:=(by positivity:0≤(b:ℝ)*n).trans nz
  have bound:(b:ℝ)^ξ≤K^ξ*Δ^4*L^2:=by
    apply (Real.rpow_le_rpow (by positivity) bl lo).trans
    rw [Real.mul_rpow (by positivity) lp.le,Real.mul_rpow kp.le (by positivity)]
    have d: (Δ^2)^ξ≤Δ^4:=by
      rw [show Δ^2=Δ^(2:ℝ) by rw [Real.rpow_two],←Real.rpow_mul dp.le,
        show Δ^4=Δ^(4:ℝ) by exact (Real.rpow_natCast Δ 4).symm]
      exact Real.rpow_le_rpow_of_exponent_le d1 (by linarith)
    have l:L^ξ≤L^2:=by rw [←Real.rpow_two];exact Real.rpow_le_rpow_of_exponent_le l1 hi
    gcongr
  have d4:1≤Δ^4:=one_le_pow₀ d1
  have l2:L≤L^2:=by nlinarith only [mul_le_mul_of_nonneg_left l1 lp.le]
  have ln:(n:ℝ)≤Δ^4*L^2*N := nl.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left l2 npos.le,le_mul_of_one_le_left (mul_nonneg (sq_nonneg L) npos.le) d4])
  have bnd:=h b n bp np Z nz
  have major:√M/√K*B b n≤√M/√K*(C*Z^ε*(K^ξ*Δ^4*L^2+Δ^4*L^2*N)):=by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact bnd.trans (mul_le_mul_of_nonneg_left (add_le_add bound ln) (by positivity))
  apply major.trans_eq
  rw [Real.rpow_sub kp,←Real.sqrt_eq_rpow];ring
end QuadraticLargeSieve.HeathBrownDyadic
