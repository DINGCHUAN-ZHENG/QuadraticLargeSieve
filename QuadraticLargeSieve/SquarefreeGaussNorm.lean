import QuadraticLargeSieve.SquarefreeFourier

/-! Exact absolute value of the genuine Gauss kernel at every odd squarefree
modulus, with either value of the quadratic character at -1. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem residue_one {N:ℕ} [NeZero N]:residueJacobi N 1=1:=by simpa using residue_int (N:=N) (1:ℤ)

theorem residue_neg_one_norm {N:ℕ} [NeZero N]: ‖residueJacobi N (-1)‖=1:=by
  have f:=residue_int (N:=N) (-1:ℤ)
  simp only [Int.cast_neg,Int.cast_one] at f
  have g:Int.gcd (-1:ℤ) N=1:=by simp
  obtain u|u:=jacobiSym.eq_one_or_neg_one g <;> simp [f,u]

theorem squarefree_gauss_sq {N:ℕ} [NeZero N] (sf:Squarefree N) (odd:Odd N):
    (ZMod.dft (residueJacobi N) 1)^2=(N:ℂ)*residueJacobi N (-1) := by
  let f:=residueJacobi N
  have E:ZMod.dft f=fun k=>f k*ZMod.dft f 1:=funext (squarefree_fourier sf odd)
  have G:=congrFun (ZMod.dft_dft f) 1
  conv_lhs at G=>rw [E,ZMod.dft_mul_const]
  simpa only [smul_eq_mul,pow_two] using G

theorem squarefree_gauss_norm {N:ℕ} [NeZero N] (sf:Squarefree N) (odd:Odd N):
    ‖ZMod.dft (residueJacobi N) 1‖=Real.sqrt N:=by
  symm;apply (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (norm_nonneg _)).mpr
  simpa only [norm_pow,norm_mul,Complex.norm_natCast,residue_neg_one_norm,mul_one] using
    (congrArg norm (squarefree_gauss_sq sf odd)).symm

theorem residue_support {N:ℕ} [NeZero N] (a:ZMod N) :
    residueJacobi N a≠0 ↔ a.val.Coprime N:=by
  simp only [residueJacobi,symbol,Int.cast_ne_zero]
  have e:=jacobiSym.eq_zero_iff_not_coprime (a:=(a.val:ℤ)) (b:=N)
  rw [Int.gcd_natCast_natCast] at e;change _ ↔ a.val.gcd N=1;simpa using not_congr e

end QuadraticLargeSieve.HeathBrownDyadic
