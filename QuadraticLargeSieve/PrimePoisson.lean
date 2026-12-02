import QuadraticLargeSieve.PrimeFourierGauss
import Mathlib.Analysis.Fourier.PoissonSummation

/-! Poisson summation for an arbitrary actual periodic weight and a Schwartz
test, with positive and negative integers and the standard Fourier convention. -/
noncomputable section
open Finset Function Filter Asymptotics
namespace QuadraticLargeSieve.HeathBrownDyadic

def intResidues (N:ℕ) [NeZero N] : ℤ ≃ ZMod N×ℤ where
  toFun n:=(n,n/N)
  invFun t:=t.1.val+N*t.2
  left_inv n:=by simp only [ZMod.val_intCast,Int.emod_add_mul_ediv]
  right_inv t:=by
    rcases t with ⟨x,k⟩
    have np : (0:ℤ)<N:=by exact_mod_cast NeZero.pos N
    have lt : (x.val:ℤ)<N:=by exact_mod_cast x.val_lt
    apply Prod.ext
    · exact (ZMod.intCast_eq_iff N _ x).mpr ⟨k,rfl⟩
    · change ((x.val:ℤ)+N*k)/N=k
      rw [Int.add_mul_ediv_left _ _ np.ne',Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) lt,zero_add]

theorem sum_int_residues {f:ℤ→ℂ} (hf:Summable f) (N:ℕ) [NeZero N] :
    ∑'n,f n=∑j:ZMod N,∑'k:ℤ,f ((j.val:ℤ)+N*k):=by
  rw [←(intResidues N).symm.tsum_eq f,Summable.tsum_prod,tsum_fintype]
  · rfl
  · exact hf.comp_injective (intResidues N).symm.injective

theorem schwartz_summable (f:SchwartzMap ℝ ℂ) : Summable (fun n:ℤ=>f (n:ℝ)) :=
  summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

theorem periodic_poisson {N:ℕ} [NeZero N] (h:ZMod N→ℂ) (f:SchwartzMap ℝ ℂ) :
    (∑'n:ℤ,h (n:ZMod N)*f ((n:ℝ)/N))=
      ∑'k:ℤ,(ZMod.dft h (-(k:ZMod N)))*(SchwartzMap.fourierTransformCLM ℝ f) (k:ℝ):=by
  let g:=SchwartzMap.fourierTransformCLM ℝ f
  let u:ℝˣ:=Units.mk0 (N:ℝ) (by exact_mod_cast NeZero.ne N)
  let F:=SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.unitsEquivAut ℝ u⁻¹) f
  have fp (x:ℝ):F x=f (x/N):=by rfl
  have fs : Summable (fun n:ℤ=>‖f ((n:ℝ)/N)‖):=(schwartz_summable F).norm
  have bound (n:ℤ):‖h (n:ZMod N)‖≤∑r:ZMod N,‖h r‖ :=
    single_le_sum (fun _ _=>norm_nonneg _) (mem_univ (n:ZMod N))
  have sum : Summable (fun n:ℤ=>h (n:ZMod N)*f ((n:ℝ)/N)):=by
    apply Summable.of_norm_bounded (fs.mul_left (∑r:ZMod N,‖h r‖))
    intro n;rw [norm_mul];exact mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)
  have phase (j:ZMod N) (k:ℤ) :
      fourier k (((j.val:ℝ)/N:ℝ):UnitAddCircle)=ZMod.stdAddChar (j*(k:ZMod N)):=by
    have hcast : j*(k:ZMod N)=(((j.val:ℤ)*k:ℤ):ZMod N):=by push_cast;rw [ZMod.natCast_zmod_val]
    rw [hcast,ZMod.stdAddChar_coe,fourier_coe_apply];push_cast;congr 1;ring
  have mod (j:ZMod N) (k:ℤ):(((j.val:ℤ)+N*k:ℤ):ZMod N)=j:=(ZMod.intCast_eq_iff N _ j).mpr ⟨k,rfl⟩
  have zz : (N:ℝ)≠0:=by exact_mod_cast NeZero.ne N
  have sc (j:ZMod N) (k:ℤ):(((j.val:ℤ)+N*k:ℤ):ℝ)/N=(j.val:ℝ)/N+k:=by push_cast;field_simp
  have hs (j:ZMod N) : Summable (fun k:ℤ=>h j*(g (k:ℝ)*ZMod.stdAddChar (j*(k:ZMod N)))):=by
    apply Summable.mul_left
    apply Summable.of_norm_bounded (schwartz_summable g).norm
    intro k;rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  rw [sum_int_residues sum N]
  simp only [mod,sc,tsum_mul_left]
  simp_rw [f.tsum_eq_tsum_fourier,phase]
  calc
    _=∑j:ZMod N,∑'k:ℤ,h j*(g (k:ℝ)*ZMod.stdAddChar (j*(k:ZMod N))):=by simp only [tsum_mul_left,g]; rfl
    _=∑'k:ℤ,∑j:ZMod N,h j*(g (k:ℝ)*ZMod.stdAddChar (j*(k:ZMod N))):=(Summable.tsum_finsetSum (fun j _=>hs j)).symm
    _=_:=by apply tsum_congr;intro k;rw [ZMod.dft_apply,sum_mul];apply sum_congr rfl;intro j _;simp only [mul_neg,neg_neg,smul_eq_mul];ring

theorem quadratic_poisson {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q) (hp:p≠2) (hq:q≠2)
    (f:SchwartzMap ℝ ℂ) :
    (∑'n:ℤ,((jacobiSym n p:ℤ):ℂ)*((jacobiSym n q:ℤ):ℂ)*f ((n:ℝ)/(p*q)))=
      ZMod.dft (jacobiProduct cop) 1*
        (∑'k:ℤ,((jacobiSym (-k) p:ℤ):ℂ)*((jacobiSym (-k) q:ℤ):ℂ)*(SchwartzMap.fourierTransformCLM ℝ f) (k:ℝ)):=by
  have e:=periodic_poisson (jacobiProduct cop) f
  simp only [jacobiProduct_int,Nat.cast_mul] at e
  rw [e,←tsum_mul_left];apply tsum_congr;intro k
  rw [fourier_product cop hp hq,←Int.cast_neg,jacobiProduct_int];ring

end QuadraticLargeSieve.HeathBrownDyadic
