import QuadraticLargeSieve.PrimeHeathBrownNorm
/-! The finite exponent iteration in Heath-Brown's argument. The
improvement and starting estimates are stated as explicit premises of
this implication. The final sharp estimate is not assumed here. -/
noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic
def Growth (ξ:ℝ):Prop:=∀ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀M N:ℕ,0<M→0<N→
  B M N≤C*((M:ℝ)*N)^ε*((M:ℝ)+(N:ℝ)^ξ)
def BlockBound:Prop:=∀ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀M N:ℕ,0<M→0<N→
  B M N≤C*((M:ℝ)*N)^ε*((M:ℝ)+N)
def improves:Prop:=∀ξ:ℝ,1<ξ→ξ≤2→Growth ξ→Growth (2-1/ξ)
def exponent (k:ℕ):ℝ:=1+1/((k:ℝ)+1)

theorem exponent_step (k:ℕ):exponent (k+1)=2-1/exponent k:=by
  simp only [exponent,Nat.cast_add,Nat.cast_one]
  have h:0<(k:ℝ)+1:=by positivity
  have t:0<(k:ℝ)+1+1:=by positivity
  field_simp;ring

theorem iterates (start:Growth 2) (improve:improves) (k:ℕ):Growth (exponent k):=by
  induction k with
  | zero=>rw [show exponent 0=2 by norm_num [exponent]];exact start
  | succ k ih=>
    rw [exponent_step]
    apply improve _ _ _ ih
    · dsimp [exponent];linarith [show 0<1/((k:ℝ)+1) by positivity]
    · dsimp [exponent]
      have e:1/((k:ℝ)+1)≤1:=by rw [div_le_iff₀ (by positivity)];simp
      linarith

theorem sharp_of_improvement (start:Growth 2) (improve:improves):BlockBound:=by
  intro ε pos
  let δ:=ε/2
  have d:0<δ:=by dsimp [δ];positivity
  obtain ⟨k,small⟩:=exists_nat_one_div_lt d
  obtain ⟨C,hC,bound⟩:=iterates start improve k δ d
  refine ⟨C,hC,fun M N hM hN=>?_⟩
  have m:1≤(M:ℝ):=by exact_mod_cast hM
  have n:1≤(N:ℝ):=by exact_mod_cast hN
  have pn:0<(N:ℝ):=by positivity
  have mn:1≤(M:ℝ)*N:=one_le_mul_of_one_le_of_one_le m n
  have f:1≤((M:ℝ)*N)^δ:=Real.one_le_rpow mn d.le
  have np:(N:ℝ)^(exponent k)≤(N:ℝ)*((M:ℝ)*N)^δ:=by
    rw [exponent,Real.rpow_add pn,Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ pn.le
    exact (Real.rpow_le_rpow_of_exponent_le n small.le).trans (Real.rpow_le_rpow pn.le (le_mul_of_one_le_left pn.le m) d.le)
  calc
    _≤C*((M:ℝ)*N)^δ*((M:ℝ)+(N:ℝ)^(exponent k)):=bound M N hM hN
    _≤C*((M:ℝ)*N)^δ*(((M:ℝ)+N)*((M:ℝ)*N)^δ):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul];exact add_le_add (le_mul_of_one_le_right (by positivity) f) np
    _=C*((M:ℝ)*N)^ε*((M:ℝ)+N):=by
      have e:ε=δ+δ:=by dsimp [δ];ring
      rw [e,Real.rpow_add (by positivity:(0:ℝ)<M*N)];ring
end QuadraticLargeSieve.HeathBrownDyadic
