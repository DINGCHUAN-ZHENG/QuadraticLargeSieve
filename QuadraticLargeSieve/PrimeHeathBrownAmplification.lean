import QuadraticLargeSieve.PrimeHeathBrownNorm
import Mathlib.Data.Nat.Squarefree

/-! Multiplication of squarefree Jacobi rows by a new prime.
The discarded rows and coefficient mass are both counted with their true divisibility
conditions. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem block_mem_exact {m M:ℕ} :
    m∈block M ↔ M<m ∧ m≤2*M ∧ Odd m ∧ Squarefree m:=by
  classical
  simp only [block,oddSquarefree,mem_filter,mem_Icc]
  constructor
  · exact fun h=>⟨h.2,h.1.1.2,h.1.2⟩
  · rintro ⟨h,u,v⟩;exact ⟨⟨⟨by omega,u⟩,v⟩,h⟩

def multiplePart (p:ℕ) (a:ℕ→ℂ) (n:ℕ):ℂ:=if p∣n then a n else 0
def primeTwist (p:ℕ) (a:ℕ→ℂ) (n:ℕ):ℂ:=a n*symbol n p

theorem row_split {p m:ℕ} (hp:p.Prime) (hm:m≠0) (N:Finset ℕ) (a:ℕ→ℂ):
    transform N a m=transform N (primeTwist p a) (p*m)+transform N (multiplePart p a) m:=by
  classical
  unfold transform
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have mul:symbol n (p*m)=symbol n p*symbol n m:=by
    unfold symbol;exact_mod_cast jacobiSym.mul_right' (n:ℤ) hp.ne_zero hm
  letI : NeZero p:=⟨hp.ne_zero⟩
  rw [mul]
  by_cases d:p∣n
  · have e:jacobiSym (n:ℤ) p=0:=jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [Int.gcd_natCast_natCast];exact fun g=>hp.coprime_iff_not_dvd.mp (Nat.coprime_comm.mp g) d)
    simp [primeTwist,multiplePart,symbol,e,d]
  · have c: (n:ℤ).gcd (p:ℤ)=1:=by rw [Int.gcd_natCast_natCast];exact (hp.coprime_iff_not_dvd.mpr d).symm
    have e:(symbol n p)^2=1:=by unfold symbol;exact_mod_cast jacobiSym.sq_one c
    simp only [multiplePart,primeTwist,if_neg d,zero_mul,add_zero]
    calc a n * symbol n m= a n * (symbol n p)^2 * symbol n m:=by rw [e,mul_one]
         _ = _:=by ring

theorem norm_primeTwist (p:ℕ) (N:Finset ℕ) (a:ℕ→ℂ):normSq N (primeTwist p a)≤normSq N a:=by
  apply sum_le_sum;intro n _
  obtain e|e|e:=jacobiSym.trichotomy (n:ℤ) p <;> simp [primeTwist,symbol,e,sq_nonneg]

theorem norm_multiplePart (p:ℕ) (N:Finset ℕ) (a:ℕ→ℂ):
    normSq N (multiplePart p a)=normSq (N.filter (p∣·)) a:=by
  classical
  simp [normSq,multiplePart,sum_filter,apply_ite]

theorem dilated_block {M p m:ℕ} (hp:p.Prime) (op:Odd p) (hm:m∈block M) (d:¬p∣m):
    p*m∈block (p*M):=by
  obtain ⟨h,l,o,s⟩:=block_mem_exact.mp hm
  apply block_mem_exact.mpr
  exact ⟨Nat.mul_lt_mul_of_pos_left h hp.pos, (Nat.mul_le_mul_left p l).trans_eq (by ring),
    op.mul o,(Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr d)).mpr ⟨hp.prime.squarefree,s⟩⟩

theorem prime_row_amplification (M N p:ℕ) (hp:p.Prime) (op:Odd p) (a:ℕ→ℂ):
    normSq (block M) (transform (block N) a)≤
      normSq ((block M).filter (p∣·)) (transform (block N) a)+
      2*B (p*M) N*normSq (block N) a+2*B M N*normSq ((block N).filter (p∣·)) a:=by
  classical
  let good:=(block M).filter (fun m=>¬p∣m)
  let t:=transform (block N) (primeTwist p a)
  let b:=transform (block N) (multiplePart p a)
  have point (m:ℕ) (hm:m∈good):‖transform (block N) a m‖^2≤2*‖t (p*m)‖^2+2*‖b m‖^2:=by
    have mm:=block_mem_exact.mp (mem_filter.mp hm).1
    rw [row_split (m:=m) hp (by omega) (block N) a]
    change ‖t (p*m)+b m‖^2≤_
    have e:‖t (p*m)+b m‖^2≤(‖t (p*m)‖+‖b m‖)^2:=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le ..)
    nlinarith only [e,sq_nonneg (‖t (p*m)‖-‖b m‖)]
  have rows:(∑m∈good,‖t (p*m)‖^2)≤normSq (block (p*M)) t:=by
    let f:ℕ↪ℕ:=⟨(p*·),fun _ _ e=>Nat.eq_of_mul_eq_mul_left hp.pos e⟩
    have sub:good.map f⊆block (p*M):=by
      intro m h
      obtain ⟨k,hk,rfl⟩:=mem_map.mp h
      exact dilated_block hp op (mem_filter.mp hk).1 (mem_filter.mp hk).2
    have hsub := sum_le_sum_of_subset_of_nonneg sub (f := fun m => ‖t m‖ ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [sum_map] at hsub
    exact hsub
  have bad:(∑m∈good,‖b m‖^2)≤normSq (block M) b:=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
  have h:=sum_le_sum point
  simp only [sum_add_distrib,←mul_sum] at h
  have g: normSq good (transform (block N) a)≤
      2*(B (p*M) N*normSq (block N) a)+2*(B M N*normSq ((block N).filter (p∣·)) a):=by
    have u:=rows.trans ((controls (p*M) N _).trans
      (mul_le_mul_of_nonneg_left (norm_primeTwist ..) (B_nonneg ..)))
    have v:=bad.trans (controls M N _)
    rw [norm_multiplePart] at v
    change (∑i∈good,‖transform (block N) a i‖^2)≤_
    linarith only [h,u,v]
  have split:=sum_filter_add_sum_filter_not (block M) (p∣·) (fun m=>‖transform (block N) a m‖^2)
  change normSq ((block M).filter (p∣·)) (transform (block N) a)+normSq good _=normSq (block M) _ at split
  linarith only [g,split]

theorem overlap_mass (P L:Finset ℕ) (a:ℕ→ℂ) (D:ℕ)
    (bound:∀n∈L,(P.filter (·∣n)).card≤D):
    (∑p∈P,normSq (L.filter (p∣·)) a)≤D*normSq L a:=by
  classical
  simp only [normSq,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro n hn
  have eq:(∑p∈P,if p∣n then ‖a n‖^2 else 0)=((P.filter (·∣n)).card:ℝ)*‖a n‖^2:=by
    rw [←sum_filter];simp
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound n hn) (sq_nonneg _)

/-- Finite scale amplification of the genuine extremal norm. For one prime in the
family the enlarged dyadic block captures a quarter of the original norm. -/
theorem finite_scale_amplification (M N D:ℕ) (P:Finset ℕ)
    (prime:∀p∈P,p.Prime ∧ Odd p) (abundant:6*D<P.card)
    (rows:∀m∈block M,(P.filter (·∣m)).card≤D)
    (cols:∀n∈block N,(P.filter (·∣n)).card≤D):
    ∃p∈P, B M N≤4*B (p*M) N:=by
  classical
  have nonempty:P.Nonempty:=card_pos.mp (by omega)
  obtain ⟨p,hp,top⟩:=P.exists_max_image (fun q=>B (q*M) N) nonempty
  refine ⟨p,hp,?_⟩
  let t:ℝ:=P.card
  let d:ℝ:=D
  let R:=B (p*M) N
  have pop:6*d<t:=by dsimp only [d,t];exact_mod_cast abundant
  have dn:0≤d:=Nat.cast_nonneg D
  have rn:0≤R:=B_nonneg .. 
  have tn:0<t:=by linarith
  have den:0<t-d:=by linarith
  let C:ℝ:=(2*t*R+2*d*B M N)/(t-d)
  have cpos:0≤C:=div_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (B_nonneg ..))) den.le
  have hB:B M N≤C:=by
    apply B_le _ _ cpos;intro a
    let E:=normSq (block N) a
    let F:=normSq (block M) (transform (block N) a)
    have en:0≤E:=sum_nonneg (fun _ _=>sq_nonneg _)
    have per (q:ℕ) (hq:q∈P):F≤
        normSq ((block M).filter (q∣·)) (transform (block N) a)+2*R*E+
        (2*B M N)*normSq ((block N).filter (q∣·)) a:=by
      have w:=prime_row_amplification M N q (prime q hq).1 (prime q hq).2 a
      have le:2*B (q*M) N*E≤2*R*E:=mul_le_mul_of_nonneg_right (by linarith only [top q hq]) en
      change F≤_ at w
      change F≤normSq _ _+2*B (q*M) N*E+_ at w
      linarith only [w,le]
    have s:=sum_le_sum per
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at s
    change t*F≤_+t*(2*R*E)+(2*B M N)*_ at s
    have u:=overlap_mass P (block M) (transform (block N) a) D rows
    change _≤d*F at u
    have v:=mul_le_mul_of_nonneg_left (overlap_mass P (block N) a D cols)
      (show 0≤2*B M N from mul_nonneg (by norm_num) (B_nonneg ..))
    change _≤(2*B M N)*(d*E) at v
    have key:(t-d)*F≤(2*t*R+2*d*B M N)*E:=by linarith only [s,u,v]
    change F≤C*E
    dsimp only [C]
    rw [div_mul_eq_mul_div,le_div_iff₀ den];linarith only [key]
  change B M N≤(2*t*R+2*d*B M N)/(t-d) at hB
  have key:=(le_div_iff₀ den).mp hB
  have mult:(t-3*d)*B M N≤(t-3*d)*(4*R):=by
    nlinarith only [key,mul_nonneg (sub_nonneg.mpr pop.le) rn]
  exact le_of_mul_le_mul_left mult (by linarith)

end QuadraticLargeSieve.HeathBrownDyadic
