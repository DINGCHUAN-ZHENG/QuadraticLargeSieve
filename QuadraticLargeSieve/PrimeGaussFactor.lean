import QuadraticLargeSieve.PrimePoisson
/-! Separation of the actual two-prime root number into the two single-prime
Gauss sums. The reciprocity factor is derived from the CRT coordinates. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

def localGauss (p:ℕ) [Fact p.Prime] : ℂ:=ZMod.dft (cχ (F:=ZMod p)) 1

theorem gauss_factors {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    (hp:p%4=1) (hq:q%4=1) : ZMod.dft (jacobiProduct cop) 1=localGauss p*localGauss q := by
  let T:=ZMod.chineseRemainder cop
  have qp:(q:ZMod p)≠0 := fun h=>by
    have d:= (ZMod.natCast_eq_zero_iff q p).mp h
    exact (Nat.Prime.not_dvd_one (Fact.out:p.Prime)) (cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) d)
  have pq:(p:ZMod q)≠0 :=fun h=>by
    have d:= (ZMod.natCast_eq_zero_iff p q).mp h
    exact (Nat.Prime.not_dvd_one (Fact.out:q.Prime)) (cop.gcd_eq_one ▸ Nat.dvd_gcd d (dvd_refl _))
  let E := ((Equiv.mulLeft₀ (q:ZMod p) qp).prodCongr (Equiv.mulLeft₀ (p:ZMod q) pq)).trans T.symm.toEquiv
  have flat (x:ZMod p) (y:ZMod q) : E (x,y)=(((q*x.val+p*y.val:ℕ)):ZMod (p*q)):=by
    apply T.injective
    change T (T.symm (_,_))=_
    rw [T.apply_symm_apply,map_natCast];ext <;> simp [Equiv.mulLeft₀]
  have chi (x:ZMod p) (y:ZMod q) :
      jacobiProduct cop (E (x,y))=(cχ (q:ZMod p)*cχ (p:ZMod q))*(cχ x*cχ y):=by
    change cχ ((T (T.symm (_,_))).1)*cχ ((T (T.symm (_,_))).2)=_
    rw [T.apply_symm_apply]
    change cχ ((q:ZMod p)*x)*cχ ((p:ZMod q)*y)=_
    simp only [cχ,map_mul,Int.cast_mul];ring
  have reciprocity : cχ (q:ZMod p)*cχ (p:ZMod q)=1:=by
    have same : cχ (q:ZMod p)=cχ (p:ZMod q):=by
      have e:=jacobiSym.quadratic_reciprocity_one_mod_four hq (Nat.odd_iff.mpr (by omega : p%2=1))
      rw [←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym] at e
      simp only [legendreSym,Int.cast_natCast] at e;unfold cχ;exact_mod_cast e
    rw [same,←pow_two];unfold cχ;exact_mod_cast quadraticChar_sq_one pq
  have angle (x:ZMod p) (y:ZMod q) :
      ZMod.stdAddChar (-(E (x,y)))=ZMod.stdAddChar (-x)*ZMod.stdAddChar (-y):=by
    rw [flat]
    have r (n m:ℕ) [NeZero m] : ZMod.stdAddChar (-(n:ZMod m))=Complex.exp (2*Real.pi*Complex.I*(-(n:ℂ))/m):=by
      have h := ZMod.stdAddChar_coe (N:=m) (-(n:ℤ))
      push_cast at h; exact h
    rw [r,←ZMod.natCast_zmod_val x,←ZMod.natCast_zmod_val y,r,r,←Complex.exp_add];congr 1
    have pn:(p:ℂ)≠0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
    have qn:(q:ℂ)≠0:=by exact_mod_cast (Fact.out:q.Prime).ne_zero
    push_cast; rw [ZMod.val_natCast_of_lt x.val_lt, ZMod.val_natCast_of_lt y.val_lt]; field_simp [pn,qn]; ring
  rw [ZMod.dft_apply,←E.sum_comp (fun k=>ZMod.stdAddChar (-(k*1)) • jacobiProduct cop k),Fintype.sum_prod_type]
  simp only [mul_one,smul_eq_mul,angle,chi,reciprocity,one_mul,localGauss,ZMod.dft_apply]
  rw [sum_mul_sum]
  apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;ring
end QuadraticLargeSieve.HeathBrownDyadic
