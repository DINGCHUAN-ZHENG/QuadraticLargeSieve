import QuadraticLargeSieve.PrimeHeathBrownDuality
/-! The actual extremal squared operator norm for the dyadic squarefree
Jacobi matrix in Heath-Brown's 1995 proof. -/
noncomputable section
open Finset Function Set
namespace QuadraticLargeSieve.HeathBrownDyadic

def values (M N:ℕ):Set ℝ:=range (fun a:ℕ→ℂ=>normSq (block M) (transform (block N) a)/normSq (block N) a)
def B (M N:ℕ):ℝ:=sSup (values M N)

theorem naive (M N:Finset ℕ) (a:ℕ→ℂ) :
    normSq M (transform N a)≤(M.card:ℝ)*N.card*normSq N a:=by
  have pt (m:ℕ) : ‖transform N a m‖^2≤(N.card:ℝ)*normSq N a:=by
    have sym (q:ℕ) : ‖symbol q m‖≤1:=by
      obtain e|e|e:=jacobiSym.trichotomy (q:ℤ) m <;> simp [symbol,e]
    have l : ‖transform N a m‖≤∑q∈N,‖a q‖:=by
      exact (norm_sum_le N (fun q=>a q*symbol q m)).trans (sum_le_sum (fun q _=>by
        rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (sym q)))
    have cs:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) N (fun _=>1) (fun q=>‖a q‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun q _=>norm_nonneg _))).mpr l).trans cs
  calc _≤∑_m∈M,(N.card:ℝ)*normSq N a:=sum_le_sum (fun m _=>pt m)
       _=_:=by simp [mul_assoc]

theorem values_bdd (M N:ℕ):BddAbove (values M N) := by
  refine ⟨((block M).card:ℝ)*(block N).card,?_⟩
  rintro _ ⟨a,rfl⟩
  have e : 0≤normSq (block N) a:=sum_nonneg (fun q _=>sq_nonneg _)
  rcases e.eq_or_lt with z|p
  · simp [←z];positivity
  · exact (div_le_iff₀ p).mpr (naive _ _ a)

theorem B_nonneg (M N:ℕ):0≤B M N:=by
  have hz : 0∈values M N:=⟨fun _=>0,by simp [normSq]⟩
  exact le_csSup (values_bdd M N) hz

theorem controls (M N:ℕ) (a:ℕ→ℂ) :
    normSq (block M) (transform (block N) a)≤B M N*normSq (block N) a:=by
  have e : 0≤normSq (block N) a:=sum_nonneg (fun q _=>sq_nonneg _)
  rcases e.eq_or_lt with z|p
  · simpa [←z] using naive (block M) (block N) a
  · exact (div_le_iff₀ p).mp (le_csSup (values_bdd M N) (mem_range_self a))

theorem B_le (M N:ℕ) {R:ℝ} (hR:0≤R)
    (h:∀a:ℕ→ℂ,normSq (block M) (transform (block N) a)≤R*normSq (block N) a) : B M N≤R:=by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨a,rfl⟩
  have e : 0≤normSq (block N) a:=sum_nonneg (fun q _=>sq_nonneg _)
  rcases e.eq_or_lt with z|p
  · simp [←z,hR]
  · exact (div_le_iff₀ p).mpr (h a)

theorem B_naive (M N:ℕ): B M N≤((block M).card:ℝ)*(block N).card:=B_le _ _ (by positivity) (naive _ _)

theorem B_symmetry (M N:ℕ):B M N≤2*B N M:=
  B_le _ _ (mul_nonneg (by norm_num) (B_nonneg _ _)) (reverse_bound M N (B N M) (B_nonneg _ _) (controls N M))
end QuadraticLargeSieve.HeathBrownDyadic
