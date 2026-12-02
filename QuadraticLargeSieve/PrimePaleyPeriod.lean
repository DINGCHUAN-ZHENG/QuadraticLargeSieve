import QuadraticLargeSieve.PrimePaleyInterval
/-! Period completion in both interval variables. Complete blocks have
zero contribution against *each* translate, even for a window spanning
arbitrarily many full Jacobi periods. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.Paley

private theorem range_period {M:ℕ} [NeZero M] (f:ZMod M→ℝ) (zeroMean:∑x,f x=0) (n:ℕ) :
    ∑k∈range n,f (k:ZMod M)=∑k∈range (n%M),f (k:ZMod M) := by
  have e (i:Fin M) : ZMod.finEquiv M i=(i.val:ZMod M) := by
    cases M with
    | zero=>exact Fin.elim0 i
    | succ M=>exact (ZMod.natCast_zmod_val (n:=M+1) (i:ZMod (M+1))).symm
  have complete : ∑k∈range M,f (k:ZMod M)=0 := by
    rw [←Fin.sum_univ_eq_sum_range (fun k=>f (k:ZMod M))]
    simp_rw [←e];exact ((ZMod.finEquiv M).toEquiv.sum_comp f).trans zeroMean
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    by_cases lt:n<M
    · rw [Nat.mod_eq_of_lt lt]
    · have remain:M+(n-M)=n:=Nat.add_sub_of_le (le_of_not_gt lt)
      have p:0<M:=Nat.pos_of_ne_zero (NeZero.ne _)
      calc _=∑k∈range (M+(n-M)),f (k:ZMod M):=by rw [remain]
           _=∑k∈range (n-M),f (k:ZMod M):=by rw [sum_range_add,complete,zero_add];simp
           _=∑k∈range ((n-M)%M),f (k:ZMod M):=ih _ (by omega)
           _=_:=by rw [←Nat.mod_eq_sub_mod (le_of_not_gt lt)]

theorem tent_reduce {M:ℕ} [NeZero M] (f:ZMod M→ℝ) (zeroMean:∑x,f x=0) (n:ℕ) :
    (∑a:Fin n,∑b:Fin n,f ((a.val:ZMod M)-b.val))=
      ∑a:Fin (n%M),∑b:Fin (n%M),f ((a.val:ZMod M)-b.val) := by
  have row (a:ZMod M) : ∑x:ZMod M,f (a-x)=0 := ((Equiv.subLeft a).sum_comp f).trans zeroMean
  have col (b:ZMod M) : ∑x:ZMod M,f (x-b)=0 := ((Equiv.subRight b).sum_comp f).trans zeroMean
  have reduce (g:ZMod M→ℝ) (h:∑x,g x=0) :
      (∑a:Fin n,g (a.val:ZMod M))=∑a:Fin (n%M),g (a.val:ZMod M):=by
    rw [Fin.sum_univ_eq_sum_range (fun k=>g (k:ZMod M)),Fin.sum_univ_eq_sum_range (fun k=>g (k:ZMod M))];exact range_period g h n
  calc
    _ = ∑a:Fin n,∑b:Fin (n%M),f ((a.val:ZMod M)-b.val) :=
      sum_congr rfl (fun a _=>reduce (fun x=>f ((a.val:ZMod M)-x)) (row _))
    _ = ∑b:Fin (n%M),∑a:Fin n,f ((a.val:ZMod M)-b.val) := sum_comm
    _ = ∑b:Fin (n%M),∑a:Fin (n%M),f ((a.val:ZMod M)-b.val) :=
      sum_congr rfl (fun b _=>reduce (fun x=>f (x-(b.val:ZMod M))) (col _))
    _ = _ := sum_comm

theorem interval_all {n p q X:ℕ} (hp:p∈primesOneModFour X) (hq:q∈primesOneModFour X) (pq:p≠q) :
    |∑a:Fin n,∑b:Fin n,realSymbol ((a.val:ℤ)-b.val) p*realSymbol ((a.val:ℤ)-b.val) q|≤(X:ℝ)*n := by
  have P:=(mem_primes.mp hp).2.1;have Q:=(mem_primes.mp hq).2.1
  letI : Fact p.Prime:=⟨P⟩
  letI : Fact q.Prime:=⟨Q⟩
  letI : NeZero (p*q):=⟨Nat.mul_ne_zero P.ne_zero Q.ne_zero⟩
  let crt:=ZMod.chineseRemainder ((Nat.coprime_primes P Q).mpr pq)
  let f (x:ZMod (p*q)):=ch (crt x).1*ch (crt x).2
  have sx : ∑a:ZMod p,ch a=0 := by
    have h:=(mem_primes.mp hp).2.2;unfold ch
    exact_mod_cast quadraticChar_sum_zero (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have z : ∑x,f x=0 := by
    change (∑x:ZMod (p*q),(fun y:ZMod p×ZMod q=>ch y.1*ch y.2) (crt x))=0
    apply (crt.toEquiv.sum_comp (fun y:ZMod p×ZMod q=>ch y.1*ch y.2)).trans
    rw [Fintype.sum_prod_type];simp only [←mul_sum,←sum_mul,sx,zero_mul]
  have rule (a b:ℕ) : f ((a:ZMod (p*q))-b)=realSymbol ((a:ℤ)-b) p*realSymbol ((a:ℤ)-b) q:=by
    simp only [f,map_sub,map_natCast,signed_at_prime,Prod.fst_sub,Prod.snd_sub,Prod.fst_natCast,Prod.snd_natCast];push_cast;rfl
  have e:=tent_reduce f z n;simp only [rule] at e
  rw [e]
  exact (interval_correlation hp hq pq (Nat.mod_lt _ (Nat.mul_pos P.pos Q.pos)).le).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mod_le n (p*q)) (Nat.cast_nonneg _))
end QuadraticLargeSieve.Paley
