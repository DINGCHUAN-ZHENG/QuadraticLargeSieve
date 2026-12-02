import QuadraticLargeSieve.PrimeHeathBrownDescent
import QuadraticLargeSieve.PrimeHeathBrownInitial
/-! Only the exponent improvement remains in the reduction to the sharp
quadratic large sieve. Both the initial norm and the rectangular recovery
are proved for the actual quadratic Jacobi matrix. -/
namespace QuadraticLargeSieve.HeathBrownDyadic
theorem rectangular_of_step (step:improves):HeathBrown:=
  heathBrown_of_improvement initial_growth step
end QuadraticLargeSieve.HeathBrownDyadic
