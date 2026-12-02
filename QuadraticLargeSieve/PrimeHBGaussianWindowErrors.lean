import QuadraticLargeSieve.PrimeHBGaussianGram

/-! Uniform, explicit scales in the physical and dual Gaussian windows.
The squarefree numerator one belongs to the first genuine row window. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Windows

def directScale (g:ℕ) (M:ℝ) (d b:ℕ):ℝ:=g*d*Real.sqrt (b/M)
def reciprocalScale (e:ℕ) (M:ℝ) (d b:ℕ):ℝ:=d*Real.sqrt ((b:ℝ)*M/e)

theorem physical_window_bounds:∃C:ℝ,0<C ∧ ∀W:Windows,∀(a c:ℕ→ℂ) (M:ℝ) (g e:ℕ),
    0<M→0<g→0<e→
    W.total a c Quartic.rawR (fun d b=>Real.log (directScale g M d b)) 0 0 ≤
      C*min 1 ((g:ℝ)*(W.lo*W.hi)*Real.sqrt ((W.M:ℝ)/M))⁻¹*W.cost a c ∧
    W.total (halfColumn a) (halfColumn c) Quartic.rawR
        (fun d b=>Real.log (reciprocalScale e M d b)) (-1/2) (-1/2) ≤
      C*min ((Real.sqrt W.N)⁻¹*(Real.sqrt W.L)⁻¹)
        ((W.lo:ℝ)*W.hi*Real.sqrt ((W.M:ℝ)*M/e))⁻¹*W.cost a c:=by
  obtain ⟨C,cp,all⟩:=gaussian_bounds
  refine ⟨C,cp,?_⟩;intro W a c M g e mp gp ep
  have rp:0<(W.M:ℝ):=by exact_mod_cast W.row_pos
  have lp:0<(W.lo:ℝ):=by exact_mod_cast W.lo_pos
  have hp:0<(W.hi:ℝ):=by exact_mod_cast W.hi_pos
  have bp (b:ℕ) (hb:b∈W.rows):(W.M:ℝ)≤b:=by exact_mod_cast row_lower W.rows_in hb
  have dp (d:ℕ) (hd:d∈W.divisors):0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (W.divisor_pos d hd)
  have al (d:ℕ) (ok:W.active d):(W.lo:ℝ)*W.hi≤d:=by exact_mod_cast W.active_low ok
  constructor
  · apply (all W a c (directScale g M) _ (by positivity) (fun d hd b hb=>?_) (fun d _ b hb ok=>?_)).1
    · have :=rp.trans_le (bp b hb);have :=dp d hd;unfold directScale;positivity
    · unfold directScale
      exact mul_le_mul (mul_le_mul_of_nonneg_left (al d ok) (Nat.cast_nonneg _))
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (bp b hb) mp.le)) (Real.sqrt_nonneg _) (by positivity)
  · apply (all W a c (reciprocalScale e M) _ (by positivity) (fun d hd b hb=>?_) (fun d _ b hb ok=>?_)).2
    · have :=rp.trans_le (bp b hb);have :=dp d hd;unfold reciprocalScale;positivity
    · unfold reciprocalScale
      exact mul_le_mul (al d ok) (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (bp b hb) mp.le) (Nat.cast_nonneg _))) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- Pointwise recovery of the physical coefficient M/(e sqrt(ij))'s
Gaussian argument, before the two column factors are separated. -/
theorem reciprocal_argument {e d b i j:ℕ} {M:ℝ} (ep:0<e) (dp:0<d) (bp:0<b) (ip : 0 < i) (jp : 0 < j) (mp:0<M):
    Real.exp (Real.log (reciprocalScale e M d b)+(-1/2)*Real.log i+(-1/2)*Real.log j)=
      d*Real.sqrt ((b:ℝ)*M/(e*i*j)):=by
  rw [real_argument (by unfold reciprocalScale;positivity) (by exact_mod_cast ip) (by exact_mod_cast jp)]
  unfold reciprocalScale
  have arg:(b:ℝ)*M/(e*i*j)=((b:ℝ)*M/e)/(i*j):=by ring
  rw [arg,Real.sqrt_div (show 0≤(b:ℝ)*M/e by positivity),Real.sqrt_mul (Nat.cast_nonneg i)]
  ring

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Windows
