import QuadraticLargeSieve.SquarefreeChirp
import QuadraticLargeSieve.PrimeGaussianPoisson

/-! Positive Poisson summation for all squarefree real characters of
positive odd discriminant, with their actual conductors. -/
noncomputable section
open Finset Function Complex
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem squarefree_frequency {Q:ℕ} [NeZero Q] (sf:Squarefree Q) (h:Q%4=1) (k:ℤ):
    ZMod.dft (residueJacobi Q) (-(k:ZMod Q))=
      (Real.sqrt Q:ℂ)*(jacobiSym k Q:ℂ):=by
  have odd:Odd Q:=Nat.odd_iff.mpr (by omega)
  rw [squarefree_fourier sf odd,←Int.cast_neg,residue_int,squarefree_positive_gauss sf h,
    jacobiSym.neg k odd,ZMod.χ₄_nat_one_mod_four h,one_mul,mul_comm]

theorem squarefree_poisson {Q:ℕ} [NeZero Q] (sf:Squarefree Q) (h:Q%4=1) (f:SchwartzMap ℝ ℂ):
    (∑'n:ℤ,(jacobiSym n Q:ℂ)*f ((n:ℝ)/Q))=
      (Real.sqrt Q:ℂ)*∑'k:ℤ,(jacobiSym k Q:ℂ)*(SchwartzMap.fourierTransformCLM ℝ f) (k:ℝ):=by
  have e:=periodic_poisson (residueJacobi Q) f
  simp only [residue_int,squarefree_frequency sf h,mul_assoc,tsum_mul_left] at e
  exact e

theorem squarefree_gaussian {Q:ℕ} [NeZero Q] (sf:Squarefree Q) (h:Q%4=1)
    {M:ℝ} (pos:0<M):
    (∑'n:ℤ,(jacobiSym n Q:ℝ)*G M n)=
      M/Real.sqrt Q*∑'k:ℤ,(jacobiSym k Q:ℝ)*G (Q/M) k:=by
  have e:=gaussian_periodic (residueJacobi Q) pos
  simp only [residue_int,squarefree_frequency sf h,mul_assoc,tsum_mul_left] at e
  have qp:0<(Q:ℝ):=by exact_mod_cast NeZero.pos Q
  have sq:=congrArg (fun x:ℝ=>(x:ℂ)) (Real.sq_sqrt qp.le)
  push_cast at sq
  have nz:(Real.sqrt Q:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr qp).ne'
  have eq:(M:ℂ)/Q*(Real.sqrt Q:ℂ)=M/(Real.sqrt Q:ℂ):=by
    rw [←sq];generalize (Real.sqrt Q:ℂ)=r at nz ⊢;field_simp
  rw [←mul_assoc,eq] at e
  apply Complex.ofReal_inj.mp
  simpa only [Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_div] using e

end QuadraticLargeSieve.HeathBrownDyadic
