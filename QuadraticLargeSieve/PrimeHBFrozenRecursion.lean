import QuadraticLargeSieve.PrimeHeathBrownBalanced

/-! The finite descent in §8 of Heath-Brown, with real (not rounded)
column cutoffs. Every layer is bounded by its predecessor times an explicit
constant, independent of the number of permissible column lengths. -/
noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem finite_column_descent (f:ℝ→ℝ) {N t A E Z:ℝ} (ht:1≤t) (hA:1≤A)
    (hE:0≤E) (hZ:0≤Z)
    (base:∀x,0≤x→x≤N→x≤t→f x≤Z)
    (step:∀x,0≤x→x≤N→t<x→∃y,0≤y ∧ y≤x/t ∧ f x≤A*(f y+E))
    (r:ℕ) (x:ℝ) (x0:0≤x) (xN:x≤N) (bound:x≤t^(r+1)) :
    f x≤(2*A)^r*(Z+E) := by
  have ht':0<t:=zero_lt_one.trans_le ht
  have c:1≤2*A:=by linarith
  have total:0≤Z+E:=by positivity
  induction r generalizing x with
  | zero =>
    simpa using (base x x0 xN (by simpa using bound)).trans (le_add_of_nonneg_right hE)
  | succ r ih =>
    by_cases small:x≤t
    · exact (base x x0 xN small).trans ((le_add_of_nonneg_right hE).trans
        (le_mul_of_one_le_left total (one_le_pow₀ c)))
    · obtain ⟨y,y0,ys,fy⟩:=step x x0 xN (lt_of_not_ge small)
      have yn:y≤N:=ys.trans ((div_le_self x0 ht).trans xN)
      have yb:y≤t^(r+1):=ys.trans ((div_le_iff₀ ht').mpr (by simpa [pow_succ] using bound))
      have e:E≤(2*A)^r*(Z+E):=(le_add_of_nonneg_left hZ).trans (le_mul_of_one_le_left total (one_le_pow₀ c))
      calc f x≤A*(f y+E):=fy
           _≤A*((2*A)^r*(Z+E)+(2*A)^r*(Z+E)):=mul_le_mul_of_nonneg_left (add_le_add (ih y y0 yn yb) e) (by linarith)
           _=_:=by rw [pow_succ];ring

theorem cutoff_root (N:ℝ) (n:1≤N) (R:ℕ) (r:0<R) :
    let t:=N^(1/(R:ℝ))
    1≤t ∧ t^R=N ∧ N≤t^(R+1) := by
  dsimp
  have pos:0<(R:ℝ):=by exact_mod_cast r
  have t:=Real.one_le_rpow n (by positivity : 0≤1/(R:ℝ))
  have e:(N^(1/(R:ℝ)))^R=N:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith)]
    field_simp
    exact Real.rpow_one N
  refine ⟨t,e,?_⟩
  rw [pow_succ,e]
  exact le_mul_of_one_le_right (by linarith) t

/-- A local kernel bound with polynomial dependence on Δ can be summed without
losses depending on the number of available column lengths. -/
theorem sum_delta_four (cut:ℕ) (G:ℕ→ℝ) (E:ℝ) (e:0≤E)
    (h:∀d∈Finset.Icc 1 cut,G d≤(d:ℝ)^4*E) :
    ∑d∈Finset.Icc 1 cut,G d≤(cut:ℝ)^5*E := by
  calc _ ≤ ∑d∈Finset.Icc 1 cut,(cut:ℝ)^4*E := by
         apply Finset.sum_le_sum;intro d hd
         exact (h d hd).trans (mul_le_mul_of_nonneg_right
           (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hd).2) 4) e)
       _ = _ := by simp [pow_succ];ring

end QuadraticLargeSieve.HeathBrownDyadic
