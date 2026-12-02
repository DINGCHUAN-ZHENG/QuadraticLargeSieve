import QuadraticLargeSieve.PrimeHBLeadingGram
import QuadraticLargeSieve.PrimeHBSectorAssembly

/-! Exact contraction of the original leading sector against the physical
cofactor Hermitian quadratic form, with its totient weight. -/
noncomputable section
open Finset ArithmeticFunction ComplexConjugate
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading
open PrimitiveRows

def densityCoeff (d:ℕ) (a:ℕ→ℂ) (n:ℕ):ℂ:=a (d*n)*(sieveDensity n:ℂ)

theorem density_coeff {i j:ℕ} (ip:0 < i) (jp:0 < j) (cp:i.Coprime j) (d:ℕ) (a:ℕ→ℂ):
    Wide.scalar i j (densityCoeff d a)=Wide.scalar (d*i) (d*j) a*sieveDensity (i*j) := by
  rw [sieveDensity_coprime ip jp cp,←sieveDensity_totient jp]
  simp only [Wide.scalar,densityCoeff,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_im,mul_zero,add_zero,sub_zero,zero_mul];ring

theorem sector_gram {x M:ℝ} {d K:ℕ} (dp:0<d) (dx:(d:ℝ)<x) (mp:0<M) (a:ℕ→ℂ):
    Physical.form (Wide.columns x) d a (fun Q=>pairMain d Q M K)=
    (quartMass*Real.sqrt M)*∑w∈Ioc K (d^2*K),highWeight d K w*
      coprimeRow (Physical.sectorCols (Wide.columns x) d) (densityCoeff d a) w := by
  let S:=Physical.sectorCols (Wide.columns x) d
  rw [Physical.form,mul_sum];simp only [coprimeRow,mul_sum]
  rw [sum_comm (s:=Ioc K (d^2*K)) (t:=S)]
  apply sum_congr rfl;intro i hi
  rw [sum_comm (s:=Ioc K (d^2*K)) (t:=S)]
  apply sum_congr rfl;intro j hj
  obtain ⟨ip,_,_,di,mem⟩:=Physical.columns_inputs dp dx hi
  obtain ⟨jp,_,_,dj,_⟩:=Physical.columns_inputs dp dx hj
  have sf:Squarefree d:=((Wide.mem_columns ((Nat.cast_nonneg d).trans dx.le)).mp mem).2.2.of_mul_left
  by_cases co:i.Coprime j
  · simp only [if_pos co,density_coeff (by omega) (by omega) co]
    rw [pair_main sf (Nat.mul_pos (by omega) (by omega)) (Nat.coprime_mul_iff_right.mpr ⟨di,dj⟩) mp,mul_sum,mul_sum]
    apply sum_congr rfl;intro w _;dsimp [highWeight,twist];ring
  · simp [co]

theorem density_energy {x:ℝ} {d:ℕ} (dp:0<d) (dx:(d:ℝ)<x) (a:ℕ→ℂ):
    normSq (Physical.sectorCols (Wide.columns x) d) (densityCoeff d a)≤normSq (Wide.columns x) a:=by
  let P:=(Wide.columns x).filter (d∣·)
  have mask:∀n∈P,d∣n:=fun _ h=>(mem_filter.mp h).2
  change normSq (Separate.quotientSet P d) _≤_
  apply LE.le.trans _ (energy_subset (show P⊆Wide.columns x from filter_subset _ _) a)
  rw [←Separate.quotient_energy P d mask a]
  apply sum_le_sum;intro n hn
  have pos:0<n:=(by have:= (Physical.columns_inputs dp dx hn).1;omega)
  have r:0≤sieveDensity n ∧ sieveDensity n≤1:=by
    rw [sieveDensity_totient pos];have pn:0<(n:ℝ):=by exact_mod_cast pos
    exact ⟨by positivity,(div_le_one pn).mpr (by exact_mod_cast Nat.totient_le n)⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  rw [densityCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.1]
  exact mul_le_of_le_one_right (norm_nonneg _) r.2

theorem sector_subset {x:ℝ} {d:ℕ} (dp:0<d) (dx:(d:ℝ)<x):
    Physical.sectorCols (Wide.columns x) d⊆oddSquarefree ⌊2*x⌋₊ := by
  intro n hn
  obtain ⟨np,od,sf,_,m⟩:=Physical.columns_inputs dp dx hn
  have og: d*n∈oddSquarefree ⌊2*x⌋₊ :=(mem_filter.mp m).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.le_mul_of_pos_left n dp).trans (metadata og).2.1⟩,od,sf⟩

end QuadraticLargeSieve.HeathBrownDyadic.Leading
