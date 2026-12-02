import QuadraticLargeSieve.PrimeFourierCompletion
/-! Normalization of the completed two-prime Fourier kernel. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem gauss_square {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    (hp:p%4=1) (hq:q%4=1) :
    (ZMod.dft (jacobiProduct cop) 1)^2=(p*q:ℕ) := by
  let f:=jacobiProduct cop
  have h1:f 1=1:=by simp [f,jacobiProduct,cχ]
  have neg1 {t:ℕ} [Fact t.Prime] (h:t%4=1) : cχ (-1:ZMod t)=1:=by
    simp only [cχ,quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n];omega : ringChar (ZMod t)≠2),ZMod.card,ZMod.χ₄_nat_one_mod_four h,Int.cast_one]
  have hm:f (-1)=1:=by simp [f,jacobiProduct,neg1 hp,neg1 hq]
  have E:ZMod.dft f=fun k=>f k*ZMod.dft f 1:=funext (fourier_product cop (by omega) (by omega))
  have G:=congrFun (ZMod.dft_dft f) 1
  conv_lhs at G=>rw [E,ZMod.dft_mul_const]
  simpa only [hm,smul_eq_mul,mul_one,pow_two] using G

theorem gauss_norm {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    (hp:p%4=1) (hq:q%4=1) :
    ‖ZMod.dft (jacobiProduct cop) 1‖=Real.sqrt ((p:ℝ)*q) := by
  symm;apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  have e:=congrArg norm (gauss_square cop hp hq)
  simpa only [norm_pow,Nat.cast_mul,Complex.norm_mul,Complex.norm_natCast] using e.symm

end QuadraticLargeSieve.HeathBrownDyadic
