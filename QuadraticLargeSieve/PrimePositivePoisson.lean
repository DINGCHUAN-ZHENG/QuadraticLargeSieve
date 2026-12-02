import QuadraticLargeSieve.PrimeGaussPhase
/-! Fully normalized quadratic Poisson formula with positive square root
and the original sign of the frequency. -/
noncomputable section
open Finset Function Complex
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem positive_poisson {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    (hp:p%4=1) (hq:q%4=1) (f:SchwartzMap ℝ ℂ) :
    (∑'n:ℤ,((jacobiSym n p:ℤ):ℂ)*((jacobiSym n q:ℤ):ℂ)*f ((n:ℝ)/(p*q)))=
      (Real.sqrt ((p:ℝ)*q):ℂ)*
        (∑'k:ℤ,((jacobiSym k p:ℤ):ℂ)*((jacobiSym k q:ℤ):ℂ)*(SchwartzMap.fourierTransformCLM ℝ f) (k:ℝ)):=by
  have e:=quadratic_poisson cop (by omega:p≠2) (by omega:q≠2) f
  have neg {u:ℕ} (h:u%4=1) (k:ℤ) : jacobiSym (-k) u=jacobiSym k u:=by
    rw [jacobiSym.neg k (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_one_mod_four h,one_mul]
  simpa only [gauss_factors cop hp hq,localGauss_positive hp,localGauss_positive hq,
    Real.sqrt_mul (Nat.cast_nonneg p),Complex.ofReal_mul,neg hp,neg hq] using e

end QuadraticLargeSieve.HeathBrownDyadic
