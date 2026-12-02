import QuadraticLargeSieve.SquarefreeGaussNorm
import QuadraticLargeSieve.PrimeAdditiveSieveParseval
import QuadraticLargeSieve.PrimeHeathBrownAmplification

/-! A row of the odd-squarefree Jacobi operator is dominated with
constant one by the energy of its reduced additive frequencies. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic
open AdditiveSieve

theorem positive_wave {d:ℕ} [NeZero d] (u:ZMod d) (n:ℕ):
    ZMod.stdAddChar (u*(n:ZMod d))=wave n (u.val/d):=by
  have e:((u.val*n:ℤ):ZMod d)=u*(n:ZMod d):=by simp
  rw [←e,ZMod.stdAddChar_coe]
  unfold wave rate
  push_cast
  congr 1
  ring

theorem row_expansion {d:ℕ} [NeZero d] (sf:Squarefree d) (odd:Odd d) (A:Finset ℕ) (a:ℕ→ℂ):
    (d:ℂ)*transform A a d=ZMod.dft (residueJacobi d) 1*
      ∑u:ZMod d,residueJacobi d u*poly A a (u.val/d):=by
  let f:=residueJacobi d
  let tau:=ZMod.dft f 1
  have each (n:ℕ):(d:ℂ)*symbol n d=tau*∑u:ZMod d,f u*wave n (u.val/d):=by
    have e:=congrFun (ZMod.dft_dft f) (-(n:ZMod d))
    rw [ZMod.dft_apply] at e
    simp only [neg_neg,mul_neg,smul_eq_mul] at e
    have sym:f (n:ZMod d)=symbol n d:=by simpa only [f,symbol,Int.cast_natCast] using residue_int (N:=d) (n:ℤ)
    rw [sym] at e
    rw [←e,mul_sum]
    apply sum_congr rfl;intro u _
    rw [squarefree_fourier sf odd,positive_wave];dsimp only [f,tau];ring
  rw [transform,mul_sum,mul_sum]
  calc _=∑n∈A,a n*(tau*∑u:ZMod d,f u*wave n (u.val/d)):=sum_congr rfl
            (fun n _=>by rw [←each];ring)
       _=_:=by
         simp only [poly,mul_sum];rw [sum_comm];apply sum_congr rfl;intro u _
         apply sum_congr rfl;intro n _;ring

private theorem residue_norm_le {d:ℕ} (u:ZMod d):‖residueJacobi d u‖≤1:=by
  obtain h|h|h:=jacobiSym.trichotomy (u.val:ℤ) d <;> simp [residueJacobi,symbol,h]

theorem row_additive_energy {d:ℕ} (pos:0<d) (sf:Squarefree d) (odd:Odd d) (A:Finset ℕ) (a:ℕ→ℂ):
    ‖transform A a d‖^2 ≤ ∑u∈(range d).filter (fun u=>u.Coprime d),‖poly A a (u/d)‖^2:=by
  classical
  letI : NeZero d:=⟨pos.ne'⟩
  let U:Finset (ZMod d):=univ.filter (fun u=>u.val.Coprime d)
  let f:=residueJacobi d
  let P (u:ZMod d):=poly A a (u.val/d)
  have cut:(∑u:ZMod d,f u*P u)=∑u∈U,f u*P u:=by
    symm;apply sum_subset (filter_subset _ _);intro u _ out
    have h:¬u.val.Coprime d:=fun k=>out (mem_filter.mpr ⟨mem_univ _,k⟩)
    rw [show f u=0 from not_ne_iff.mp (h ∘ (residue_support u).mp),zero_mul]
  have lin:‖∑u∈U,f u*P u‖≤∑u∈U,‖P u‖:=(norm_sum_le ..).trans (sum_le_sum (fun u _=>by
    rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (residue_norm_le u)))
  have cs:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) U (fun _=>1) (fun u=>‖P u‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have count:U.card≤d:=by simpa using card_le_card (filter_subset (fun u:ZMod d=>u.val.Coprime d) univ)
  have en:0≤∑u∈U,‖P u‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have quad:=((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr lin).trans
    (cs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count : (U.card:ℝ)≤d) en))
  have e:=congrArg norm (row_expansion sf odd A a)
  simp only [norm_mul,Complex.norm_natCast,squarefree_gauss_norm sf odd] at e
  change (d:ℝ)*‖transform A a d‖=Real.sqrt d*‖∑u:ZMod d,f u*P u‖ at e
  rw [cut] at e
  have z:=congrArg (fun t:ℝ=>t^2) e
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] at z
  have p:0<(d:ℝ):=by exact_mod_cast pos
  have E:‖transform A a d‖^2≤∑u∈U,‖P u‖^2:=by
    exact le_of_mul_le_mul_left ((show (d:ℝ)*‖transform A a d‖^2=‖∑u∈U,f u*P u‖^2 from
      mul_left_cancel₀ p.ne' (by nlinarith only [z])) ▸ quad) p
  refine E.trans_eq ?_
  apply sum_bij' (fun (u:ZMod d) _=>u.val) (fun (u:ℕ) _=>(u:ZMod d))
  · intro u hu;exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(mem_filter.mp hu).2⟩
  · intro u hu;apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hu).1)] using (mem_filter.mp hu).2
  · intro u _;exact ZMod.natCast_zmod_val _
  · intro u hu;exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hu).1)
  · intro u _;rfl

end QuadraticLargeSieve.HeathBrownDyadic
