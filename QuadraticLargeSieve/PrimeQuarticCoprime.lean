import QuadraticLargeSieve.PrimeQuarticMain
import QuadraticLargeSieve.PrimeSquarefreeKernel

/-! Removal of both bad prime factors in a quartic cofactor sum. Exact
inclusion-exclusion proves a uniform main term for both sides of Poisson. -/
noncomputable section
open Finset Function Filter Set
namespace QuadraticLargeSieve.HeathBrownDyadic

def quartWeight (r:ℝ) (n:ℕ) := if n=0 then 0 else quart r n
def restricted (d:ℕ) (r:ℝ) (n:ℕ) := if d∣n then quartWeight r n else 0
def goodCofactors (p q:ℕ) (r:ℝ):=∑'n:ℕ,if p∣n ∨ q∣n then 0 else quartWeight r n
def coprimeDensity (p q:ℕ) :ℝ:=(1-(p:ℝ)⁻¹)*(1-(q:ℝ)⁻¹)

private theorem weight_summable {r:ℝ} (hr:0<r):Summable (quartWeight r):=by
  apply (summable_nat_add_iff 1).mp
  simpa [quartWeight] using quart_summable hr

private theorem weight_sum {r:ℝ} (hr:0<r):(∑'n:ℕ,quartWeight r n)=quartSum r:=by
  have e:=(weight_summable hr).sum_add_tsum_nat_add 1
  simpa [quartWeight,quartSum] using e.symm

private theorem res_summable {r:ℝ} (hr:0<r) (d:ℕ): Summable (restricted d r):=by
  apply Summable.of_norm_bounded (weight_summable hr).norm;intro n
  by_cases h:d∣n <;> simp [restricted,h]

theorem restricted_sum {d:ℕ} (hd:0<d) {r:ℝ} (hr:0<r) :
    (∑'n:ℕ,restricted d r n)=quartSum (r*d):=by
  have inj:Injective (fun k:ℕ=>d*k):=fun _ _ h=>Nat.eq_of_mul_eq_mul_left hd h
  have sub : support (restricted d r)⊆Set.range (fun k:ℕ=>d*k):=by
    intro n hn;by_contra absent
    have bad:¬d∣n:=fun ⟨k,h⟩=>absent ⟨k,h.symm⟩
    exact hn (if_neg bad)
  rw [←inj.tsum_eq sub,←weight_sum (mul_pos hr (by exact_mod_cast hd))]
  apply tsum_congr;intro n
  simp only [restricted,dvd_mul_right,if_true,quartWeight,Nat.mul_eq_zero,hd.ne',false_or,Nat.cast_mul]
  by_cases z:n=0 <;> simp [z,quart,mul_assoc]

theorem cofactor_split {p q:ℕ} (pp:0<p) (qp:0<q) (cop:p.Coprime q) {r:ℝ} (hr:0<r):
    goodCofactors p q r=quartSum r-quartSum (r*p)-quartSum (r*q)+quartSum (r*(p*q)):=by
  have eq (n:ℕ):
      (if p∣n ∨ q∣n then 0 else quartWeight r n)=quartWeight r n-restricted p r n-restricted q r n+restricted (p*q) r n:=by
    have iff:(p*q)∣n↔p∣n∧q∣n:=⟨fun h=>⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,fun h=>cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h:p∣n <;> by_cases j:q∣n <;> simp [h,j,iff,restricted]
  unfold goodCofactors;simp only [eq]
  rw [((weight_summable hr).sub (res_summable hr p)|>.sub (res_summable hr q)).tsum_add (res_summable hr _),
      ((weight_summable hr).sub (res_summable hr p)).tsum_sub (res_summable hr q),
      (weight_summable hr).tsum_sub (res_summable hr p),weight_sum hr,restricted_sum pp hr,restricted_sum qp hr,
      restricted_sum (Nat.mul_pos pp qp) hr,Nat.cast_mul]

theorem cofactor_error {p q:ℕ} (pp:0<p) (qp:0<q) (cop:p.Coprime q) {r:ℝ} (hr:0<r):
    |goodCofactors p q r-coprimeDensity p q*quartMass/r|≤2:=by
  have ppos:(0:ℝ)<p:=by exact_mod_cast pp
  have qpos:(0:ℝ)<q:=by exact_mod_cast qp
  have a:=quart_discrepancy hr
  have b:=quart_discrepancy (mul_pos hr ppos)
  have c:=quart_discrepancy (mul_pos hr qpos)
  have d:=quart_discrepancy (mul_pos hr (mul_pos ppos qpos))
  have e:coprimeDensity p q*quartMass/r=
      quartMass/r-quartMass/(r*p)-quartMass/(r*q)+quartMass/(r*(p*q)):=by
    unfold coprimeDensity;field_simp;ring
  rw [cofactor_split pp qp cop hr,e,abs_le];constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

theorem main_cancel {p q:ℕ} (pp:0<p) (qp:0<q) (cop:p.Coprime q) {A r:ℝ} (a:0<A) (hr:0<r):
    |A*goodCofactors p q (A*r)-goodCofactors p q r|≤2*(A+1):=by
  let D:=coprimeDensity p q*quartMass
  have e : A*(D/(A*r))=D/r:=by field_simp
  have u:=cofactor_error pp qp cop (mul_pos a hr);have v:=cofactor_error pp qp cop hr
  change |goodCofactors p q (A*r)-D/(A*r)|≤2 at u
  change |goodCofactors p q r-D/r|≤2 at v
  calc _=|A*(goodCofactors p q (A*r)-D/(A*r))-(goodCofactors p q r-D/r)|:=by rw [mul_sub,e];congr 1;ring
       _≤|A*(goodCofactors p q (A*r)-D/(A*r))|+|goodCofactors p q r-D/r|:=abs_sub _ _
       _≤_:=by rw [abs_mul,abs_of_pos a];linarith [mul_le_mul_of_nonneg_left u a.le]

end QuadraticLargeSieve.HeathBrownDyadic
