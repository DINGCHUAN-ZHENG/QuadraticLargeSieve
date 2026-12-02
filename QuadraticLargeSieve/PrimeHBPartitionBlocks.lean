import QuadraticLargeSieve.PrimeHBWindowAssembly

/-! Build the finite divisor partition without any input choice of divisor
window. Every divisor of every two-column product is included. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition
def Data.ofBlocks {B N L:ℕ} {S P Q:Finset ℕ} (rows:S⊆oddSquarefree B) (left:P⊆block N)
    (right:Q⊆block L) (np:0<N) (lp:0<L):Data where
  B:=B
  N:=N
  L:=L
  S:=S
  P:=P
  Q:=Q
  D:=Icc 1 ((2*N)*(2*L))
  rows:=rows
  left:=left
  right:=right
  dp:=fun _ h=>Nat.ne_zero_of_lt (mem_Icc.mp h).1
  np:=np
  lp:=lp

theorem Data.ofBlocks_covers {B N L:ℕ} {S P Q:Finset ℕ} (rows:S⊆oddSquarefree B) (left:P⊆block N)
    (right:Q⊆block L) (np:0<N) (lp:0<L) {i j:ℕ} (hi:i∈P) (hj:j∈Q):
    (i*j).divisors⊆(Data.ofBlocks rows left right np lp).D := covers_products left right hi hj

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition
