import QuadraticLargeSieve.PrimePaleyTensor

/-! A short integer interval, embedded into the two actual prime fields.
All differences here are signed, including negative and zero arguments. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.Paley

def realSymbol (a : ℤ) (q : ℕ) : ℝ := jacobiSym a q

theorem symbol_abs (a : ℤ) (q : ℕ) : |realSymbol a q|≤1 := by
  obtain e|e|e:=jacobiSym.trichotomy a q <;> simp [realSymbol,e]

theorem signed_at_prime (a : ℤ) (q : ℕ) [Fact q.Prime] :
    realSymbol a q=ch (a:ZMod q) := by rw [realSymbol,←jacobiSym.legendreSym.to_jacobiSym];rfl

theorem interval_correlation {n p q X : ℕ} (hp : p∈primesOneModFour X) (hq : q∈primesOneModFour X)
    (pq : p≠q) (width : n≤p*q) :
    |∑a:Fin n,∑b:Fin n, realSymbol ((a.val:ℤ)-b.val) p*realSymbol ((a.val:ℤ)-b.val) q|≤(X:ℝ)*n := by
  have P:=(mem_primes.mp hp).2.1;have Q:=(mem_primes.mp hq).2.1
  letI : Fact p.Prime:=⟨P⟩
  letI : Fact q.Prime:=⟨Q⟩
  let crt:=ZMod.chineseRemainder ((Nat.coprime_primes P Q).mpr pq)
  let emb : Fin n ↪ (ZMod p×ZMod q) :=
    ⟨fun i=>crt (i.val:ZMod (p*q)),fun a b eq=>by
      have v:= (ZMod.natCast_eq_natCast_iff' ..).mp (crt.injective eq)
      rw [Nat.mod_eq_of_lt (a.isLt.trans_le width),Nat.mod_eq_of_lt (b.isLt.trans_le width)] at v
      exact Fin.ext v⟩
  have form (i:Fin n) : emb i=((i.val:ZMod p),(i.val:ZMod q)) := map_natCast crt i.val
  have rule (a b:Fin n) : kernel (emb a) (emb b)=
      realSymbol ((a.val:ℤ)-b.val) p*realSymbol ((a.val:ℤ)-b.val) q := by
    rw [kernel,form,form,signed_at_prime,signed_at_prime];push_cast;rfl
  have op : ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n];have h:=(mem_primes.mp hp).2.2;omega
  have oq : ringChar (ZMod q)≠2:=by rw [ZMod.ringChar_zmod_n];have h:=(mem_primes.mp hq).2.2;omega
  have e:=tent_injective op oq emb
  simp_rw [rule] at e
  simp only [ZMod.card] at e
  apply e.trans (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [pow_two]
  exact mul_le_mul (by exact_mod_cast (mem_primes.mp hp).1) (by exact_mod_cast (mem_primes.mp hq).1)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end QuadraticLargeSieve.Paley
