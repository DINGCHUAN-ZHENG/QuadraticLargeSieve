import QuadraticLargeSieve.SquarefreeGaussNorm

/-! At every primitive additive character, squaring the argument of that
character and weighting its argument by the squarefree Jacobi character
have the same complete sum. Proved at every odd squarefree modulus. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

def SquareTest (N:ℕ) [NeZero N]:Prop:=∀ψ:AddChar (ZMod N) ℂ,ψ.IsPrimitive →
    (∑x:ZMod N,ψ (x^2))=∑x:ZMod N,residueJacobi N x*ψ x

theorem squareTest_prime {p:ℕ} [Fact p.Prime] (odd:Odd p):SquareTest p:=by
  intro ψ hψ
  have char:ringChar (ZMod p)≠2:=by
    rw [ZMod.ringChar_zmod_n];have ho:=Nat.odd_iff.mp odd;omega
  have zero:∑x:ZMod p,ψ x=0:=by
    have h:=AddChar.sum_eq_zero_of_ne_one (@hψ 1 one_ne_zero)
    simpa only [AddChar.mulShift_apply,one_mul] using h
  rw [square_push char];simp only [add_mul,one_mul,sum_add_distrib,zero,add_zero,residue_prime]

theorem squareTest_product {p q:ℕ} [NeZero p] [NeZero q] [NeZero (p*q)]
    (cop:p.Coprime q) (A:SquareTest p) (B:SquareTest q) :SquareTest (p*q):=by
  intro ψ hψ
  let T:=ZMod.chineseRemainder cop
  let a:ZMod p→+ZMod (p*q):=T.symm.toAddMonoidHom.comp (AddMonoidHom.inl (ZMod p) (ZMod q))
  let b:ZMod q→+ZMod (p*q):=T.symm.toAddMonoidHom.comp (AddMonoidHom.inr (ZMod p) (ZMod q))
  let φ:=ψ.compAddMonoidHom a
  let η:=ψ.compAddMonoidHom b
  have L : φ.IsPrimitive:=by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero p
    intro x e
    have eq: T.symm (x,0)=0:=(hψ.zmod_char_eq_one_iff _ _).mp e
    exact congrArg Prod.fst ((T.symm.injective (eq.trans T.symm.map_zero.symm)) : (x,(0:ZMod q))=0)
  have R : η.IsPrimitive:=by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero q
    intro x e
    have eq:T.symm (0,x)=0:=(hψ.zmod_char_eq_one_iff _ _).mp e
    exact congrArg Prod.snd ((T.symm.injective (eq.trans T.symm.map_zero.symm)) : ((0:ZMod p),x)=0)
  have split (x:ZMod p)(y:ZMod q):ψ (T.symm (x,y))=φ x*η y:=by
    change _=ψ (T.symm (x,0))*ψ (T.symm (0,y))
    rw [←AddChar.map_add_eq_mul,←map_add];simp
  have square (x:ZMod p)(y:ZMod q):ψ ((T.symm (x,y))^2)=φ (x^2)*η (y^2):=by
    rw [←map_pow];exact split _ _
  have lin (x:ZMod p)(y:ZMod q):residueJacobi (p*q) (T.symm (x,y))*ψ (T.symm (x,y))=
      (residueJacobi p x*φ x)*(residueJacobi q y*η y):=by
    rw [residue_crt cop,show ZMod.chineseRemainder cop (T.symm (x,y))=(x,y) from T.apply_symm_apply _,split];ring
  rw [←T.symm.toEquiv.sum_comp (fun t=>ψ (t^2)),←T.symm.toEquiv.sum_comp (fun t=>residueJacobi (p*q) t*ψ t),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [RingEquiv.toEquiv_eq_coe,EquivLike.coe_coe,square,lin,←mul_sum,←sum_mul,A φ L,B η R]

theorem squarefree_squareTest (N:ℕ) [NeZero N] (sq:Squarefree N) (odd:Odd N):SquareTest N:=by
  have hrec:=induction_on_primes (motive:=fun n=>∀[NeZero n],Squarefree n→Odd n→SquareTest n)
    (by intro h;exact False.elim (h.out rfl))
    (by intro _ _ _ ψ _;simp [residueJacobi,symbol];exact congrArg ψ (Subsingleton.elim _ _))
    (fun p a hp ih _ sf o=>by
      have sc:=Nat.coprime_of_squarefree_mul sf
      have sa:=sf.of_mul_right
      letI : NeZero a:=⟨sa.ne_zero⟩
      letI : Fact p.Prime:=⟨hp⟩
      exact squareTest_product sc (squareTest_prime (Nat.odd_mul.mp o).1) (ih sa (Nat.odd_mul.mp o).2))
  exact hrec N sq odd

theorem squarefree_positive_gauss {N:ℕ} [NeZero N] (sq:Squarefree N) (h:N%4=1):
    ZMod.dft (residueJacobi N) 1=(Real.sqrt N:ℂ):=by
  have odd:Odd N:=Nat.odd_iff.mpr (by omega)
  have v:=squarefree_squareTest N sq odd (ZMod.stdAddChar (N:=N)) (ZMod.isPrimitive_stdAddChar N)
  have neg (j:ZMod N):residueJacobi N (-j)=residueJacobi N j:=by
    have l:=residue_int (N:=N) (-(j.val:ℤ))
    rw [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val,jacobiSym.neg _ odd,ZMod.χ₄_nat_one_mod_four h,one_mul] at l
    exact l
  rw [ZMod.dft_apply,←Equiv.sum_comp (Equiv.neg (ZMod N)) (fun j=>ZMod.stdAddChar (-(j*1)) • residueJacobi N j)]
  simp only [Equiv.neg_apply,mul_one,neg_neg,smul_eq_mul,neg]
  rw [show (∑x:ZMod N,ZMod.stdAddChar x*residueJacobi N x)=chirp N by simpa [chirp,mul_comm] using v.symm]
  exact chirp_positive h
end QuadraticLargeSieve.HeathBrownDyadic
