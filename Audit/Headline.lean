import QuadraticLargeSieve

/-! Audit file: axioms and statements of the headline results.  Not part of the library. -/

#print axioms QuadraticLargeSieve.quadratic_large_sieve
#check @QuadraticLargeSieve.quadratic_large_sieve

#print axioms QuadraticLargeSieve.HeathBrownDyadic.heathBrown
#print QuadraticLargeSieve.HeathBrown

-- Corollaries for primes `≡ 1 (mod 4)` (bilinear form of the sieve)
#print axioms QuadraticLargeSieve.weighted_of_sieve
#check @QuadraticLargeSieve.weighted_of_sieve
