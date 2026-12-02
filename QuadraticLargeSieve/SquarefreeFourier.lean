import QuadraticLargeSieve.PrimePositivePoisson
import Mathlib.Data.Nat.Factorization.Induction
/-! Complete Fourier covariance of the genuine Jacobi symbol at every odd
squarefree modulus, including singular frequencies. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

def residueJacobi (N:ℕ) (x:ZMod N):ℂ:=symbol x.val N

theorem residue_int {N:ℕ} [NeZero N] (x:ℤ):
    residueJacobi N (x:ZMod N)=(jacobiSym x N:ℂ):=by
  unfold residueJacobi symbol
  exact_mod_cast (show jacobiSym ((x:ZMod N).val:ℤ) N=jacobiSym x N by rw [ZMod.val_intCast];exact (jacobiSym.mod_left x N).symm)

theorem residue_prime {p:ℕ} [Fact p.Prime] (x:ZMod p): residueJacobi p x=cχ x:=by
  have e:=residue_int (N:=p) (x.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,←jacobiSym.legendreSym.to_jacobiSym] at e
  simpa [cχ,legendreSym] using e

theorem residue_crt {p q:ℕ} [NeZero p] [NeZero q] (cop:p.Coprime q) (x:ZMod (p*q)):
    residueJacobi (p*q) x=residueJacobi p ((ZMod.chineseRemainder cop) x).1*
      residueJacobi q ((ZMod.chineseRemainder cop) x).2:=by
  let T:=ZMod.chineseRemainder cop
  have e:T x=((x.val:ZMod p),(x.val:ZMod q)):=by
    exact (congrArg T (ZMod.natCast_zmod_val x)).symm.trans (map_natCast T x.val)
  change _=residueJacobi p (T x).1*residueJacobi q (T x).2
  rw [e];change residueJacobi (p*q) x=residueJacobi p (x.val:ZMod p)*residueJacobi q (x.val:ZMod q)
  have cast (n:ℕ) [NeZero n] : residueJacobi n (x.val:ZMod n)=((jacobiSym x.val n:ℤ):ℂ):=by
    simpa only [Int.cast_natCast] using residue_int (N:=n) (x.val:ℤ)
  rw [cast,cast]
  unfold residueJacobi symbol;rw [jacobiSym.mul_right,Int.cast_mul]

def Pull (N:ℕ) [NeZero N]:Prop:=∀(a:ZMod N)(w:ZMod N→ℂ),
  (∑x:ZMod N,residueJacobi N x*w (a*x))=residueJacobi N a*(∑x:ZMod N,residueJacobi N x*w x)

theorem pull_product {p q:ℕ} [NeZero p] [NeZero q] [NeZero (p*q)] (cop:p.Coprime q) (A:Pull p) (B:Pull q):Pull (p*q):=by
  intro a w
  let T:=ZMod.chineseRemainder cop
  let W (x:ZMod p×ZMod q):=w (T.symm x)
  have all (v:ZMod p×ZMod q→ℂ) : (∑x:ZMod (p*q),residueJacobi (p*q) x*v (T x))=
      ∑x:ZMod p,∑y:ZMod q,residueJacobi p x*(residueJacobi q y*v (x,y)):=by
    rw [←Fintype.sum_prod_type' (fun x y=>residueJacobi p x*(residueJacobi q y*v (x,y)))]
    simp_rw [residue_crt cop, mul_assoc]
    exact T.toEquiv.sum_comp (fun t=>residueJacobi p t.1*(residueJacobi q t.2*v t))
  have left (x:ZMod (p*q)) : w (a*x)=W ((T a)*(T x)):=by simp [W,←map_mul]
  have right (x:ZMod (p*q)):w x=W (T x):=by simp [W]
  have row (x:ZMod p) : (∑y:ZMod q,residueJacobi p x*(residueJacobi q y*W (((T a).1*x,(T a).2*y))))=
      residueJacobi q (T a).2*(residueJacobi p x*(∑y:ZMod q,residueJacobi q y*W ((T a).1*x,y))):=by
    rw [←mul_sum,B (T a).2 (fun y=>W ((T a).1*x,y))];ring
  calc _=∑x:ZMod p,∑y:ZMod q,residueJacobi p x*(residueJacobi q y*W (((T a).1*x,(T a).2*y))):=by
         simp_rw [left];exact all (fun z=>W ((T a)*z))
       _=residueJacobi p (T a).1*residueJacobi q (T a).2*(∑x:ZMod p,∑y:ZMod q,residueJacobi p x*(residueJacobi q y*W (x,y))):=by
         simp_rw [row];rw [←mul_sum,A (T a).1 (fun x=>∑y:ZMod q,residueJacobi q y*W (x,y))]
         simp_rw [←mul_sum];ring
       _=_:=by rw [←all W];simp only [←right];rw [residue_crt cop]

theorem squarefree_pull (N:ℕ) [NeZero N] (sq:Squarefree N) (odd:Odd N):Pull N:=by
  have hrec:=induction_on_primes (motive:=fun n=>∀[NeZero n],Squarefree n→Odd n→Pull n)
    (by intro h;exact False.elim (h.out rfl))
    (by intro _ _ _ a w;simp [residueJacobi,symbol,Subsingleton.elim a 1])
    (fun p a hp ih _ sf o=>by
      have sc:=Nat.coprime_of_squarefree_mul sf
      have sa:=sf.of_mul_right
      letI : NeZero a:=⟨sa.ne_zero⟩
      letI : Fact p.Prime:=⟨hp⟩
      apply pull_product sc _ (ih sa (Nat.odd_mul.mp o).2)
      intro x w
      simp only [residue_prime];exact character_pull (by rw [ZMod.ringChar_zmod_n];have z:=Nat.odd_iff.mp (Nat.odd_mul.mp o).1;omega) x w)
  exact hrec N sq odd

theorem squarefree_fourier {N:ℕ} [NeZero N] (sq:Squarefree N) (odd:Odd N) (k:ZMod N):
    ZMod.dft (residueJacobi N) k=residueJacobi N k*ZMod.dft (residueJacobi N) 1:=by
  have h:=squarefree_pull N sq odd k (fun x=>ZMod.stdAddChar (-x))
  simpa only [ZMod.dft_apply,smul_eq_mul,mul_one,mul_comm k,mul_comm (residueJacobi N _)] using h
end QuadraticLargeSieve.HeathBrownDyadic
