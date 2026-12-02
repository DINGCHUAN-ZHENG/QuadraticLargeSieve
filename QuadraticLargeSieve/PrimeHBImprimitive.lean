import QuadraticLargeSieve.PrimeHBPrimitiveRows

/-! Exact Poisson transformation after removing a common divisor from the
actual two columns. The Möbius factor is retained both in the character
and in the transformed scale. -/
noncomputable section
open Finset Function Set ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows

theorem conductor_mod_four {d a b:ℕ} (od:Odd d) (oa:Odd a) (ob:Odd b)
    (same:(d*a)%4=(d*b)%4):(a*b)%4=1:=by
  have D:d%4=1 ∨ d%4=3:=by have:=Nat.odd_iff.mp od;omega
  have A:a%4=1 ∨ a%4=3:=by have:=Nat.odd_iff.mp oa;omega
  have B:b%4=1 ∨ b%4=3:=by have:=Nat.odd_iff.mp ob;omega
  rw [Nat.mul_mod d a 4,Nat.mul_mod d b 4] at same;rw [Nat.mul_mod a b 4]
  rcases D with h|h <;> rcases A with j|j <;> rcases B with k|k <;> simp [h,j,k] at same ⊢

theorem ramified {d a b:ℕ} (dp:d≠0) (ap:a≠0) (bp:b≠0) (n:ℕ):
    ch (d*a) n*ch (d*b) n=(if n.Coprime d then ch (a*b) n else 0):=by
  letI : NeZero d:=⟨dp⟩
  simp only [ch,jacobiSym.mul_right' _ dp ap,jacobiSym.mul_right' _ dp bp,jacobiSym.mul_right' _ ap bp,Int.cast_mul]
  by_cases h:n.Coprime d
  · have sq:(jacobiSym (n:ℤ) d:ℝ)^2=1:=by exact_mod_cast jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast];exact h)
    rw [if_pos h];linear_combination (jacobiSym (n:ℤ) a:ℝ)*(jacobiSym (n:ℤ) b:ℝ)*sq
  · have nz:jacobiSym (n:ℤ) d=0:=jacobiSym.eq_zero_iff_not_coprime.mpr (by rw [Int.gcd_natCast_natCast];exact h)
    simp [h,nz]

def masked (d Q:ℕ) (M:ℝ) (n:Positive):ℝ:=if n.val.Coprime d then term Q M n else 0
def multiple (e Q:ℕ) (M:ℝ) (n:Positive):ℝ:=if e∣n.val then term Q M n else 0

theorem multiple_sum (Q:ℕ) {e:ℕ} (ep:0<e) {M:ℝ} (mp:0<M):
    (∑'n:Positive,multiple e Q M n)=ch Q e*mass Q (M/e):=by
  let emul (k:Positive):Positive:=⟨e*k.val,Nat.mul_pos ep k.2⟩
  have inj:Injective emul:=fun x y h=>Subtype.ext (Nat.eq_of_mul_eq_mul_left ep (congrArg Subtype.val h))
  have supp:support (multiple e Q M)⊆Set.range emul:=by
    intro n hn;by_contra H
    have bad:¬e∣n.val:=by
      rintro ⟨k,hk⟩;have kp:0<k:=by by_contra! z;have v:=n.2;simp [Nat.eq_zero_of_le_zero z] at hk;omega
      exact H ⟨⟨k,kp⟩,Subtype.ext hk.symm⟩
    exact hn (if_neg bad)
  rw [←inj.tsum_eq supp,mass,←tsum_mul_left]
  apply tsum_congr;intro n
  have q:0<(e:ℝ):=by exact_mod_cast ep
  have g:G M (emul n).val=G (M/e) n.val:=by
    unfold G;congr 2;change (((e*n.val:ℕ):ℝ)/M)^2=_;push_cast;field_simp
  change (if e∣e*n.val then term Q M (emul n) else 0)=_
  rw [if_pos (dvd_mul_right ..),term,g,term]
  change ch Q ((e*n.val:ℕ):ℤ)*_=_
  simp only [ch,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul];ring

theorem masked_sum {d:ℕ} (dp:d≠0) (Q:ℕ) {M:ℝ} (mp:0<M):
    (∑'n:Positive,masked d Q M n)=
      ∑e∈d.divisors,(μ e:ℝ)*ch Q e*mass Q (M/e):=by
  classical
  have point (n:Positive):masked d Q M n=∑e∈d.divisors,(μ e:ℝ)*multiple e Q M n:=by
    have v:(∑e∈d.divisors,if e∣n.val then (μ e:ℝ) else 0)=(if n.val.Coprime d then (1:ℝ) else 0):=by
      exact_mod_cast divisor_coprime_test dp n.val
    have l:masked d Q M n=(∑e∈d.divisors,if e∣n.val then (μ e:ℝ) else 0)*term Q M n:=by
      rw [v];by_cases h:n.val.Coprime d <;> simp [masked,h]
    rw [l,sum_mul];apply sum_congr rfl;intro e _;by_cases h:e∣n.val <;> simp [multiple,h]
  have s (e:ℕ):Summable (multiple e Q M):=by
    apply Summable.of_norm_bounded (summable_pos Q mp).norm;intro n;by_cases h:e∣n.val <;> simp [multiple,h]
  simp_rw [point];rw [Summable.tsum_finsetSum (fun e _=>(s e).mul_left _)]
  apply sum_congr rfl;intro e he
  rw [tsum_mul_left,multiple_sum Q (Nat.pos_of_mem_divisors he) mp,mul_assoc]

theorem masked_poisson {d Q:ℕ} (dp:d≠0) (ql:1<Q) (sq:Squarefree Q) (hm:Q%4=1) {M:ℝ} (mp:0<M):
    (∑'n:Positive,masked d Q M n)=
      ∑e∈d.divisors,(μ e:ℝ)*ch Q e*(M/e/Real.sqrt Q)*
        (∑'b:SquarefreePositive,row Q (Q/(M/e)) b):=by
  rw [masked_sum dp Q mp];apply sum_congr rfl;intro e he
  have ep:0<(e:ℝ):=by exact_mod_cast Nat.pos_of_mem_divisors he
  have r:0<M/e:=div_pos mp ep
  rw [positive_poisson ql sq hm r,mass_rows sq.ne_zero (div_pos (by exact_mod_cast Nat.pos_of_ne_zero sq.ne_zero) r)]
  ring

end QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows
