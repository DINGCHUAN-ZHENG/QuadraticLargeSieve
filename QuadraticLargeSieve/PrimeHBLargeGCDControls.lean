import QuadraticLargeSieve.PrimeHBLargeGCDNorm

/-! Finite column Hilbert-norm bounds for both Gaussian forms. -/
noncomputable section
open Finset Function Set
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

def lOne (S:Finset ℕ) (a:ℕ→ℂ) := ∑i∈S,‖a i‖
theorem cs (S:Finset ℕ) (a:ℕ→ℂ) : (lOne S a)^2≤S.card*normSq S a := by
  have h:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) S (fun _=>1) (fun i=>‖a i‖)
  simpa [lOne,normSq] using h

def rowPair (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ) (m:Positive) :=
  ∑i∈S,∑j∈S,if Nat.gcd i j=d then pairTerm i j a m else 0

theorem pair_bound (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ) (m:Positive) :
    |rowPair S d a m|≤(lOne S a)^2:=by
  calc _≤∑i∈S,|∑j∈S,if Nat.gcd i j=d then pairTerm i j a m else 0|:=abs_sum_le_sum_abs .. 
       _≤∑i∈S,∑j∈S,‖a i‖*‖a j‖:=by
         apply sum_le_sum;intro i _
         apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro j _
         split_ifs;exact pair_abs ..;simp;positivity
       _=_:=by simp [lOne,pow_two,sum_mul,mul_sum];rw [sum_comm]

theorem pair_summable {M:ℝ} (pos:0<M) (K:ℕ) (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ) :
    Summable (fun m:Positive=>weight M K m*rowPair S d a m) :=
  summable_bounded pos K (pair_bound S d a)

def cap (M:ℝ) (K:ℕ) (S:Finset ℕ) : ℝ := (∑'m:Positive,weight M K m)*S.card

theorem form_bound {M:ℝ} (pos:0<M) (K:ℕ) (S:Finset ℕ) (a:ℕ→ℂ) {F:Positive→ℝ}
    (le:∀m,|F m|≤(lOne S a)^2):
    ∑'m:Positive,weight M K m*F m≤cap M K S*normSq S a := by
  have s:=weight_summable pos K
  calc _≤∑'m:Positive,weight M K m*(lOne S a)^2:=by
         apply Summable.tsum_le_tsum (fun m=>mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le m)) (weight_nonneg ..))
           (summable_bounded pos K le) (s.mul_right _)
       _≤_:=by rw [tsum_mul_right];unfold cap;rw [mul_assoc];exact mul_le_mul_of_nonneg_left (cs S a) (tsum_nonneg (weight_nonneg M K))

private theorem energy_bound (S:Finset ℕ) (a:ℕ→ℂ) (m:Positive) :
    |‖transpose S a m.val‖^2|≤(lOne S a)^2 := by
  rw [abs_of_nonneg (sq_nonneg _)];apply (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr
  exact row_le ..

private theorem ratio {F E U:ℝ} (nn:0≤E) (bound:F≤U*E) (u:0≤U) : F/E≤U := by
  rcases nn.eq_or_lt with h|h;simpa [←h] using u
  exact (div_le_iff₀ h).mpr bound

theorem B_bounds {M:ℝ} (N:ℝ) (pos:0<M) (K:ℕ) :
    BddAbove (Set.range (fun a:ℕ→ℂ=>rowForm M K (columns N) a/normSq (columns N) a)) :=
  by
  refine ⟨cap M K (columns N),?_⟩
  rintro _ ⟨a,rfl⟩;apply ratio (sum_nonneg (fun _ _=>sq_nonneg _))
    (form_bound pos K _ a (energy_bound _ a))
  exact mul_nonneg (tsum_nonneg (weight_nonneg M K)) (by positivity)

theorem C_bounds {M:ℝ} (N:ℝ) (pos:0<M) (K d:ℕ) :
    BddAbove (Set.range (fun a:ℕ→ℂ=>pairForm M K (columns N) d a/normSq (columns N) a)) :=
  by
  refine ⟨cap M K (columns N),?_⟩
  rintro _ ⟨a,rfl⟩;apply ratio (sum_nonneg (fun _ _=>sq_nonneg _))
    (form_bound pos K _ a (pair_bound _ d a))
  exact mul_nonneg (tsum_nonneg (weight_nonneg M K)) (by positivity)

theorem B_nonnegative {M:ℝ} (N:ℝ) (pos:0<M) (K:ℕ):0≤B M N K := by
  apply le_csSup (B_bounds N pos K);exact ⟨fun _=>0,by simp [normSq]⟩

theorem C_nonnegative {M:ℝ} (N:ℝ) (pos:0<M) (K d:ℕ):0≤C M N K d := by
  apply le_csSup (C_bounds N pos K d);exact ⟨fun _=>0,by simp [normSq]⟩

theorem control_B {M:ℝ} (N:ℝ) (pos:0<M) (K:ℕ) (a:ℕ→ℂ) :
    rowForm M K (columns N) a≤B M N K*normSq (columns N) a := by
  rcases (sum_nonneg (s:=columns N) (fun i _=>sq_nonneg ‖a i‖)).eq_or_lt with z|p
  · change 0=normSq (columns N) a at z
    simpa [←z,rowForm] using form_bound pos K (columns N) a (energy_bound _ a)
  · exact (div_le_iff₀ p).mp (le_csSup (B_bounds N pos K) (Set.mem_range_self a))

theorem control_C {M:ℝ} (N:ℝ) (pos:0<M) (K d:ℕ) (a:ℕ→ℂ) :
    pairForm M K (columns N) d a≤C M N K d*normSq (columns N) a := by
  rcases (sum_nonneg (s:=columns N) (fun i _=>sq_nonneg ‖a i‖)).eq_or_lt with z|p
  · change 0=normSq (columns N) a at z
    simpa [←z,pairForm,rowPair] using form_bound pos K (columns N) a (pair_bound _ d a)
  · exact (div_le_iff₀ p).mp (le_csSup (C_bounds N pos K d) (Set.mem_range_self a))

end QuadraticLargeSieve.HeathBrownDyadic.Wide
