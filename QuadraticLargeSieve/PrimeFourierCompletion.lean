import QuadraticLargeSieve.PrimePaleyPeriod
import Mathlib.Analysis.Fourier.ZMod

/-! Exact completion at two distinct genuinely prime moduli. Under the
ordinary discrete Fourier transform, the actual Jacobi product is an
eigenfunction, at all frequencies including the two singular residue axes. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

def cχ {F:Type*} [Field F] [Fintype F] [DecidableEq F] (x:F):ℂ:=(quadraticChar F x:ℤ)

theorem character_pull {F:Type*} [Field F] [Fintype F] [DecidableEq F] (odd:ringChar F≠2)
    (a:F) (w:F→ℂ) : (∑x:F,cχ x*w (a*x))=cχ a*(∑x:F,cχ x*w x) := by
  by_cases z:a=0
  · subst a;simp only [zero_mul,←sum_mul]
    have zero : ∑x:F,cχ x=0 := by unfold cχ;exact_mod_cast quadraticChar_sum_zero (F:=F) odd
    rw [zero,zero_mul];simp [cχ]
  · have same (x:F) : cχ x=cχ a*cχ (a*x):=by
      unfold cχ;rw [map_mul,Int.cast_mul,←mul_assoc,←pow_two]
      have q : (((quadraticChar F a:ℤ):ℂ))^2=1 := by exact_mod_cast quadraticChar_sq_one z
      rw [q,one_mul]
    calc
      _=cχ a*∑x:F,cχ (a*x)*w (a*x):=by rw [mul_sum];apply sum_congr rfl;intro x _;rw [←mul_assoc,←same]
      _=_:=congrArg (fun t=>cχ a*t) (Equiv.sum_comp (Equiv.mulLeft₀ a z) (fun t=>cχ t*w t))

def jacobiProduct {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q) (u:ZMod (p*q)):ℂ:=
    cχ ((ZMod.chineseRemainder cop) u).1*cχ ((ZMod.chineseRemainder cop) u).2

theorem jacobiProduct_int {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q) (u:ℤ):
    jacobiProduct cop (u:ZMod (p*q))=((jacobiSym u p:ℤ):ℂ)*((jacobiSym u q:ℤ):ℂ):=by
  simp only [jacobiProduct,map_intCast,Prod.fst_intCast,Prod.snd_intCast,cχ,
    ←jacobiSym.legendreSym.to_jacobiSym];rfl

theorem product_pull {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q) (hp:p≠2) (hq:q≠2)
    (a:ZMod (p*q)) (w:ZMod (p*q)→ℂ) :
    (∑x:ZMod (p*q),jacobiProduct cop x*w (a*x))=jacobiProduct cop a*(∑x:ZMod (p*q),jacobiProduct cop x*w x) := by
  let T:=ZMod.chineseRemainder cop
  have pOdd:ringChar (ZMod p)≠2:=by simpa only [ZMod.ringChar_zmod_n] using hp
  have qOdd:ringChar (ZMod q)≠2:=by simpa only [ZMod.ringChar_zmod_n] using hq
  let W (x:ZMod p×ZMod q):=w (T.symm x)
  have pass (g:ZMod p×ZMod q→ℂ) : (∑x:ZMod (p*q),g (T x))=∑x,g x:=T.toEquiv.sum_comp g
  have all (v:ZMod p×ZMod q→ℂ) : (∑x:ZMod (p*q),jacobiProduct cop x*v (T x))=
      ∑x:ZMod p,∑y:ZMod q,cχ x*(cχ y*v (x,y)):=by
    rw [←Fintype.sum_prod_type' (fun x y=>cχ x*(cχ y*v (x,y)))]
    simpa only [jacobiProduct,mul_assoc] using pass (fun t=>cχ t.1*(cχ t.2*v t))
  have left (x:ZMod (p*q)) : w (a*x)=W ((T a)*(T x)):=by simp [W,←map_mul]
  have right (x:ZMod (p*q)):w x=W (T x):=by simp [W]
  have row (x:ZMod p) : (∑y:ZMod q,cχ x*(cχ y*W (((T a).1*x,(T a).2*y))))=
      cχ (T a).2*(cχ x*(∑y:ZMod q,cχ y*W ((T a).1*x,y))):=by
    rw [←mul_sum,character_pull qOdd (T a).2 (fun y=>W ((T a).1*x,y))];ring
  calc _=∑x:ZMod p,∑y:ZMod q,cχ x*(cχ y*W (((T a).1*x,(T a).2*y))):=by
         simp_rw [left];exact all (fun z=>W ((T a)*z))
       _=cχ (T a).1*cχ (T a).2*(∑x:ZMod p,∑y:ZMod q,cχ x*(cχ y*W (x,y))):=by
         simp_rw [row];rw [←mul_sum,character_pull pOdd (T a).1 (fun x=>∑y:ZMod q,cχ y*W (x,y))]
         simp_rw [←mul_sum];ring
       _=_:=by rw [←all W];simp only [←right];rfl

theorem fourier_product {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q) (hp:p≠2) (hq:q≠2)
    (k:ZMod (p*q)) :
    ZMod.dft (jacobiProduct cop) k=jacobiProduct cop k*ZMod.dft (jacobiProduct cop) 1 := by
  have h:=product_pull cop hp hq k (fun x=>ZMod.stdAddChar (-x))
  simpa only [ZMod.dft_apply,smul_eq_mul,mul_one,mul_comm k,mul_comm (jacobiProduct cop _)] using h

end QuadraticLargeSieve.HeathBrownDyadic
