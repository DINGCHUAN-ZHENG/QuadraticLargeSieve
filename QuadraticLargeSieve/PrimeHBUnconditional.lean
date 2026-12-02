import QuadraticLargeSieve.PrimeHBPhysicalErrors

/-! The sharp quadratic large sieve for all complex coefficients on odd
squarefree integers, with the initial exponent, improvement and full
dyadic recovery discharged. -/
namespace QuadraticLargeSieve.HeathBrownDyadic
theorem heathBrown : HeathBrown :=
  Physical.rectangular_of_actual_errors (fun _ lo _ grow _ ep=>Physical.actual_errors lo.le grow ep)
end QuadraticLargeSieve.HeathBrownDyadic
