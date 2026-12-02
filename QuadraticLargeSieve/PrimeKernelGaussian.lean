import QuadraticLargeSieve.PrimeGaussianPoisson

/-! Exact separation by the ordinary squarefree core of the genuine
positive-integer Jacobi-weighted Gaussian. -/
noncomputable section
open Finset Function Filter Set
namespace QuadraticLargeSieve.HeathBrownDyadic

def posNat : ℕ≃Positive where
  toFun n:=⟨n+1,Nat.succ_pos _⟩
  invFun n:=n.val-1
  left_inv n:=by simp
  right_inv n:=Subtype.ext (by change n.val-1+1=n.val;have p:=n.property;omega)

def positiveTerm (p q:ℕ) (M:ℝ) (m:Positive):ℝ:=J p q m.val*G M m.val
def sourceMass (p q:ℕ) (M:ℝ):ℝ:=∑'m:Positive,positiveTerm p q M m
def rowTerm (p q:ℕ) (M:ℝ) (b:SquarefreePositive):ℝ:=
  J p q b.val*goodCofactors p q (Real.sqrt (b.val/M))

theorem J_le (p q:ℕ) (n:ℤ):|J p q n|≤1:=by
  rw [J,abs_mul];apply mul_le_one₀ _ (abs_nonneg _) _ <;> apply Paley.symbol_abs

theorem real_pair_summable (p q:ℕ) {M:ℝ} (hp:0<M): Summable (fun n:ℤ=>J p q n*G M n):=by
  apply Summable.of_norm_bounded (G_summable hp);intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<G M n from Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (J_le ..)

theorem pos_summable (p q:ℕ) {M:ℝ} (hp:0<M):Summable (positiveTerm p q M):=by
  have e : Injective (fun n:Positive=>(n.val:ℤ)):=fun a b h=>Subtype.ext (by change (a.val:ℤ)=(b.val:ℤ) at h;exact_mod_cast h)
  have h := (real_pair_summable p q hp).comp_injective e
  exact h.congr (fun n => by simp [positiveTerm])

theorem source_half {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (hp:p%4=1) (hq:q%4=1) {M:ℝ} (m:0<M):
    (∑'n:ℤ,J p q n*G M n)=2*sourceMass p q M := by
  let F (n:ℤ):=J p q n*G M n
  have ev (n:ℤ):F (-n)=F n:=by
    have rule {u:ℕ} (h:u%4=1):jacobiSym (-n) u=jacobiSym n u:=by
      rw [jacobiSym.neg n (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_one_mod_four h,one_mul]
    simp only [F,J,rule hp,rule hq,G,Int.cast_neg,neg_div,neg_sq]
  have zero:F 0=0:=by
    have hg:jacobiSym (0:ℤ) p=0:=jacobiSym.eq_zero_iff.mpr ⟨(Fact.out:p.Prime).ne_zero,by simpa using (Fact.out:p.Prime).ne_one⟩
    simp [F,J,hg]
  have S:=real_pair_summable p q m
  have sn : Summable (fun n:ℕ=>F n):=S.comp_injective Nat.cast_injective
  have h:=tsum_nat_add_neg (f:=F) S
  simp only [ev,zero,add_zero,←two_mul,tsum_mul_left] at h
  rw [←h,sourceMass,←posNat.tsum_eq (positiveTerm p q M)]
  congr 1
  have e:=sn.sum_add_tsum_nat_add 1
  simp only [sum_range_one,Nat.cast_zero,zero,zero_add] at e
  rw [←e]; apply tsum_congr; intro n; simp [F,positiveTerm,posNat]

theorem cofactor_sum (p q:ℕ) {r:ℝ} (hr:0<r):
    (∑'k:Positive,if p∣k.val ∨ q∣k.val then 0 else quart r k.val)=goodCofactors p q r:=by
  let f (k:ℕ):=if p∣k ∨ q∣k then 0 else quartWeight r k
  have bound : Summable f:=by
    apply Summable.of_norm_bounded (show Summable (fun n:ℕ=>‖quart r n‖) by
      apply (summable_nat_add_iff 1).mp;simpa using (quart_summable hr).norm)
    intro n;by_cases h : p∣n ∨ q∣n <;> by_cases z:n=0 <;> simp [f,h,z,quartWeight]
  have e:=bound.sum_add_tsum_nat_add 1
  simp only [sum_range_one,show f 0=0 from if_pos (Or.inl (dvd_zero p)),zero_add] at e
  rw [←posNat.tsum_eq]
  simpa [f,quartWeight,posNat,goodCofactors] using e

theorem kernel_row {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (hp:p%4=1) (hq:q%4=1) {M:ℝ} (pm:0<M)
    (b:SquarefreePositive):
    (∑'k:Positive,positiveTerm p q M (multiply (b,k)))=rowTerm p q M b:=by
  have bp:0<(b.val:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero b.2.ne_zero
  let r:=Real.sqrt (b.val/M)
  have rp:0<r:=Real.sqrt_pos.mpr (div_pos bp pm)
  have sq:r^2=b.val/M:=Real.sq_sqrt (div_pos bp pm).le
  have form (u:ℕ) [Fact u.Prime] (k:Positive):
      jacobiSym ((k.val^2*b.val:ℕ):ℤ) u=(if u∣k.val then 0 else jacobiSym b.val u):=by
    rw [Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left]
    by_cases d:u∣k.val
    · have e:((k.val:ℕ):ℤ).gcd u≠1:=by rw [Int.gcd_natCast_natCast];exact fun g=>(Fact.out:u.Prime).coprime_iff_not_dvd.mp (Nat.Coprime.symm g) d
      rw [if_pos d,jacobiSym.pow_left,jacobiSym.eq_zero_iff_not_coprime.mpr e];simp
    · have e:((k.val:ℕ):ℤ).gcd u=1:=by rw [Int.gcd_natCast_natCast];exact ((Fact.out:u.Prime).coprime_iff_not_dvd.mpr d).symm.gcd_eq_one
      rw [if_neg d,jacobiSym.sq_one' e,one_mul]
  have g (k:Positive):G M (multiply (b,k)).val=quart r k.val:=by
    unfold G quart;congr 1;change -Real.pi*((((k.val^2*b.val:ℕ):ℝ))/M)^2=_
    push_cast;rw [mul_pow,show r^4=(r^2)^2 by ring,sq];ring
  rw [rowTerm,←cofactor_sum p q rp,←tsum_mul_left]
  apply tsum_congr;intro k;unfold positiveTerm;rw [g];unfold J
  change (jacobiSym ((k.val^2*b.val:ℕ):ℤ) p:ℝ)*(jacobiSym ((k.val^2*b.val:ℕ):ℤ) q:ℝ)*_=_
  rw [form,form];by_cases a:p∣k.val <;> by_cases c:q∣k.val <;> simp [a,c]

theorem kernel_mass {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (hp:p%4=1) (hq:q%4=1) {M:ℝ} (pm:0<M) :
    sourceMass p q M=∑'b:SquarefreePositive,rowTerm p q M b := by
  have s:= (pos_summable p q pm).comp_injective kernelEquiv.injective
  change Summable (fun z:SquarefreePositive×Positive=>positiveTerm p q M (multiply z)) at s
  rw [sourceMass,quadratic_core_sum,Summable.tsum_prod s];apply tsum_congr;exact kernel_row hp hq pm

end QuadraticLargeSieve.HeathBrownDyadic
