import QuadraticLargeSieve.PrimeHBDiscarded
import QuadraticLargeSieve.PrimeHBGramContraction

/-! Reindexing the genuine sector by its coprime column cofactors, including
the monochromatic column condition that makes the positive-row transform valid. -/
noncomputable section
open Finset Function Set
namespace QuadraticLargeSieve.HeathBrownDyadic
namespace Physical

def sectorCols (S:Finset ℕ) (d:ℕ):Finset ℕ:=Separate.quotientSet (S.filter (d∣·)) d

theorem mem_sectorCols {S:Finset ℕ} {d i:ℕ} (dp:0<d):i∈sectorCols S d ↔ d*i∈S:=by
  constructor
  · intro h;obtain ⟨n,hn,rfl⟩:=mem_image.mp h;rw [Nat.mul_div_cancel' (mem_filter.mp hn).2];exact (mem_filter.mp hn).1
  · intro h;apply mem_image.mpr;exact ⟨d*i,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left i dp⟩

theorem sector_sum {R:Type*} [AddCommMonoid R] (S:Finset ℕ) {d:ℕ} (dp:0<d) (F:ℕ→ℕ→R):
    (∑u∈S,∑v∈S,if u.gcd v=d then F u v else 0)=
      ∑i∈sectorCols S d,∑j∈sectorCols S d,if i.Coprime j then F (d*i) (d*j) else 0:=by
  classical
  let P:=S.filter (d∣·)
  have restr:(∑u∈S,∑v∈S,if u.gcd v=d then F u v else 0)=∑u∈P,∑v∈P,if u.gcd v=d then F u v else 0:=by
    simp only [P,sum_filter];apply sum_congr rfl;intro u _
    by_cases a:d∣u
    · rw [if_pos a];apply sum_congr rfl;intro v _
      by_cases b:d∣v
      · rw [if_pos b]
      · rw [if_neg b,if_neg (fun (eq:u.gcd v=d)=>b (eq ▸ Nat.gcd_dvd_right u v))]
    · rw [if_neg a];apply sum_eq_zero;intro v _;exact if_neg (fun (eq:u.gcd v=d)=>a (eq ▸ Nat.gcd_dvd_left u v))
  rw [restr,Separate.quotient_sum P d (fun _ h=>(mem_filter.mp h).2)]
  apply sum_congr rfl;intro i _
  rw [Separate.quotient_sum P d (fun _ h=>(mem_filter.mp h).2)]
  apply sum_congr rfl;intro j _
  have h:(d*i).gcd (d*j)=d ↔ i.Coprime j:=by
    rw [Nat.gcd_mul_left];change d*i.gcd j=d ↔ i.gcd j=1
    exact ⟨fun h=>Nat.eq_of_mul_eq_mul_left dp (by simpa using h),fun h=>by rw [h,mul_one]⟩
  by_cases c:i.Coprime j
  · rw [if_pos c,if_pos (h.mpr c)]
  · rw [if_neg c,if_neg (fun a=>c (h.mp a))]

def form (S:Finset ℕ) (d:ℕ) (a:ℕ→ℂ) (f:ℕ→ℝ):ℝ:=
  ∑i∈sectorCols S d,∑j∈sectorCols S d,if i.Coprime j then Wide.scalar (d*i) (d*j) a*f (i*j) else 0

theorem columns_inputs {N:ℝ} {d:ℕ} (dp:0<d) (dN:(d:ℝ)<N) {i:ℕ} (hi:i∈sectorCols (Wide.columns N) d):
    1 < i ∧ Odd i ∧ Squarefree i ∧ d.Coprime i ∧ (d*i:ℕ)∈Wide.columns N:=by
  have h:=(mem_sectorCols dp).mp hi
  have e:=(Wide.mem_columns ((Nat.cast_nonneg d).trans dN.le)).mp h
  refine ⟨?_,(Nat.odd_mul.mp e.2.1).2,e.2.2.of_mul_right,Nat.coprime_of_squarefree_mul e.2.2,h⟩
  apply lt_of_not_ge;intro no
  have x:(d*i:ℕ)≤d:=(Nat.mul_le_mul_left d no).trans_eq (mul_one d)
  exact (not_le_of_gt dN) ((by exact_mod_cast x :(d*i:ℕ)≤(d:ℝ)) |>.trans' e.1.1.le)

theorem sector_decomposition {N M:ℝ} {d:ℕ} (dp:0<d) (dN:(d:ℝ)<N) (mp:0<M)
    (K:ℕ) (a:ℕ→ℂ) (mono:Wide.Mono a):
    let V:=form (Wide.columns N) d a
    Wide.pairForm M K (Wide.columns N) d a=
      V (fun Q=>PrimitiveRows.pairMain d Q M K)+V (fun Q=>PrimitiveRows.dualError d Q M K)-
      V (fun Q=>PrimitiveRows.directError d Q M K)+V (fun Q=>PrimitiveRows.discarded d Q M K):=by
  classical
  obtain ⟨color,_,col⟩:=mono
  simp only [Wide.contract mp,sector_sum _ dp,form,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  obtain ⟨ip,io,si,_,ic⟩:=columns_inputs dp dN hi
  obtain ⟨jp,jo,sj,_,_⟩:=columns_inputs dp dN hj
  by_cases h:i.Coprime j
  · simp only [if_pos h]
    by_cases ci:(d*i)%4=color
    · by_cases cj:(d*j)%4=color
      · have od:Odd d:=(Nat.odd_mul.mp ((Wide.mem_columns ((Nat.cast_nonneg d).trans dN.le)).mp ic).2.1).1
        have ql:1 < i*j:=(lt_of_lt_of_le ip (Nat.le_mul_of_pos_right i (by omega)))
        rw [PrimitiveRows.pair_decomposition dp.ne' (by omega) (by omega) ql ((Nat.squarefree_mul h).mpr ⟨si,sj⟩)
          (PrimitiveRows.conductor_mod_four od io jo (ci.trans cj.symm)) mp]
        ring
      · simp [Wide.scalar,col _ cj]
    · simp [Wide.scalar,col _ ci]
  · simp [h]

end Physical
end QuadraticLargeSieve.HeathBrownDyadic
