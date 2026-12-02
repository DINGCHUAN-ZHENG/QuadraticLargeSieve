import QuadraticLargeSieve.SquarefreeCofactors
import QuadraticLargeSieve.PrimeKernelReciprocity

/-! Gaussian row formulas for a pair of arbitrary squarefree columns after
removing their common factor. The positive half of Poisson requires the even
primitive character Q ≡ 1 (mod 4), and its missing zero term requires Q>1. -/
noncomputable section
open Finset Function Set
namespace QuadraticLargeSieve.HeathBrownDyadic
namespace PrimitiveRows

def ch (Q:ℕ) (n:ℤ):ℝ:=(jacobiSym n Q:ℝ)
def term (Q:ℕ) (M:ℝ) (n:Positive):ℝ:=ch Q n.val*G M n.val
def mass (Q:ℕ) (M:ℝ):ℝ:=∑'n:Positive,term Q M n
def row (Q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  ch Q b.val*primitiveCofactors Q (Real.sqrt (b.val/M))

theorem summable_int (Q:ℕ) {M:ℝ} (m:0<M):Summable (fun n:ℤ=>ch Q n*G M n):=by
  apply Summable.of_norm_bounded (G_summable m);intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<G M n from Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Paley.symbol_abs ..)

theorem summable_pos (Q:ℕ) {M:ℝ} (m:0<M):Summable (term Q M):=by
  have h:Injective (fun x:Positive=>(x.val:ℤ)):=fun a b e=>Subtype.ext (by change (a.val:ℤ)=(b.val:ℤ) at e;exact_mod_cast e)
  exact ((summable_int Q m).comp_injective h).congr (fun n => by simp [term])

theorem half {Q:ℕ} (large:1<Q) (hm:Q%4=1) {M:ℝ} (m:0<M):
    (∑'n:ℤ,ch Q n*G M n)=2*mass Q M:=by
  let F (n:ℤ):=ch Q n*G M n
  have odd:Odd Q:=Nat.odd_iff.mpr (by omega)
  have ev (n:ℤ):F (-n)=F n:=by
    simp only [F,ch,G,jacobiSym.neg n odd,ZMod.χ₄_nat_one_mod_four hm,one_mul,Int.cast_neg,neg_div,neg_sq]
  have zero:F 0=0:=by
    have h:jacobiSym 0 Q=0:=jacobiSym.eq_zero_iff.mpr ⟨by omega,by simpa using large.ne'⟩
    simp [F,ch,h]
  have s:=summable_int Q m
  have sn:Summable (fun n:ℕ=>F n):=s.comp_injective (Nat.cast_injective (R:=ℤ))
  have e:=tsum_nat_add_neg (f:=F) s
  simp only [ev,zero,add_zero,←two_mul,tsum_mul_left] at e
  rw [←e,mass,←posNat.tsum_eq (term Q M)]
  congr 1;have h:=sn.sum_add_tsum_nat_add 1
  simp only [sum_range_one,Nat.cast_zero,zero,zero_add] at h
  rw [←h]; apply tsum_congr; intro n; simp [F,term,posNat]

theorem positive_poisson {Q:ℕ} (large:1<Q) (sf:Squarefree Q) (hq:Q%4=1) {M:ℝ} (m:0<M):
    mass Q M=M/Real.sqrt Q*mass Q (Q/M):=by
  letI : NeZero Q:=⟨sf.ne_zero⟩
  have e:=squarefree_gaussian sf hq m
  change (∑'n:ℤ,ch Q n*G M n)=M/Real.sqrt Q* ∑'k:ℤ,ch Q k*G (Q/M) k at e
  have r:0<(Q:ℝ)/M:=div_pos (by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero) m
  rw [half large hq m,half large hq r] at e;linarith only [e]

theorem sample_coprime (Q:ℕ) {r:ℝ} (hr:0<r):
    (∑'k:Positive,if k.val.Coprime Q then quart r k.val else 0)=primitiveCofactors Q r:=by
  let f (k:ℕ):=if k.Coprime Q then quartWeight r k else 0
  have s:Summable f:=by
    apply Summable.of_norm_bounded (show Summable (fun n:ℕ=>‖quart r n‖) by
      apply (summable_nat_add_iff 1).mp;simpa using (quart_summable hr).norm)
    intro n;change ‖if n.Coprime Q then quartWeight r n else 0‖≤‖quart r n‖
    by_cases h:n.Coprime Q
    · rw [if_pos h];by_cases z:n=0 <;> simp [quartWeight,z]
    · rw [if_neg h,norm_zero];exact norm_nonneg _
  have e:=s.sum_add_tsum_nat_add 1
  have z:f 0=0:=by simp [f,quartWeight]
  simp only [sum_range_one,z,zero_add] at e
  rw [←posNat.tsum_eq]
  simpa [f,quartWeight,posNat,primitiveCofactors] using e

theorem square_cofactor {Q:ℕ} (pos:Q≠0) (k b:ℕ):
    ch Q ((k^2*b:ℕ):ℤ)=(if k.Coprime Q then ch Q b else 0):=by
  letI:NeZero Q:=⟨pos⟩
  unfold ch;rw [Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left]
  by_cases g:k.Coprime Q
  · rw [if_pos g,jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast];exact g),one_mul]
  · rw [if_neg g,jacobiSym.pow_left,jacobiSym.eq_zero_iff_not_coprime.mpr (by rw [Int.gcd_natCast_natCast];exact g)]
    norm_num

theorem kernel_row {Q:ℕ} (q:Q≠0) {M:ℝ} (m:0<M) (b:SquarefreePositive):
    (∑'k:Positive,term Q M (multiply (b,k)))=row Q M b:=by
  have bp:0<(b.val:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero b.2.ne_zero
  let r:=Real.sqrt (b.val/M)
  have rp:0<r:=Real.sqrt_pos.mpr (div_pos bp m)
  have sq:r^2=b.val/M:=Real.sq_sqrt (div_pos bp m).le
  rw [row,←sample_coprime Q rp,←tsum_mul_left]
  apply tsum_congr;intro k
  have eq:G M (multiply (b,k)).val=quart r k.val:=by
    unfold G quart;congr 1;change -Real.pi*((((k.val^2*b.val:ℕ):ℝ))/M)^2=_
    push_cast;rw [mul_pow,show r^4=(r^2)^2 by ring,sq];ring
  rw [term,eq]
  change ch Q ((k.val^2*b.val:ℕ):ℤ)*_ = _
  rw [square_cofactor q];by_cases h:k.val.Coprime Q <;> simp [h]

theorem rows_summable {Q:ℕ} (q:Q≠0) {M:ℝ} (m:0<M):Summable (row Q M):=by
  have s:Summable (fun z:SquarefreePositive×Positive=>term Q M (multiply z)):=(summable_pos Q m).comp_injective kernelEquiv.injective
  exact s.prod.congr (kernel_row q m)

theorem mass_rows {Q:ℕ} (q:Q≠0) {M:ℝ} (m:0<M):mass Q M=∑'b:SquarefreePositive,row Q M b:=by
  have s:Summable (fun z:SquarefreePositive×Positive=>term Q M (multiply z)):=(summable_pos Q m).comp_injective kernelEquiv.injective
  rw [mass,quadratic_core_sum,Summable.tsum_prod s];apply tsum_congr;exact kernel_row q m

end PrimitiveRows
end QuadraticLargeSieve.HeathBrownDyadic
