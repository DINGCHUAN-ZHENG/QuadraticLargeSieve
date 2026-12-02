import QuadraticLargeSieve.PrimeHBAnisotropic
import QuadraticLargeSieve.PrimeHBLargeGCDSame
import QuadraticLargeSieve.PrimeHeathBrownReduction

noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

/-- Lemma 7, for the actual Gaussian pair norms restricted to one residue
class modulo four. The descent through large common divisors is a theorem. -/
theorem anisotropic_of_same {ξ:ℝ} (lo:1<ξ) (hi:ξ≤2) (g:Growth ξ)
    (small:SmallKernelFor Csame ξ) : Anisotropic ξ :=
  anisotropic_of_small_kernel lo hi g (fun _ ep=>lemma_two_same ep) small

/-- The only premise here is the small-gcd Poisson/cancellation estimate
for the actual operators. The preceding exponent-two large sieve, Lemma 2,
the finite-column descent, and the rectangular recovery are all proved. -/
theorem rectangular_of_same
    (small:∀ξ:ℝ,1<ξ→ξ≤2→Growth ξ→SmallKernelFor Csame ξ) : HeathBrown :=
  rectangular_of_step (fun ξ lo hi g => balanced_growth lo (anisotropic_of_same lo hi g (small ξ lo hi g)))

end QuadraticLargeSieve.HeathBrownDyadic.Wide
