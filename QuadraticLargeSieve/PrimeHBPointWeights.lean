import QuadraticLargeSieve.PrimeHBExpandedGram

/-! The real errors from completed column pairs have exactly the
logarithmic weights that appear in the concrete complex Gram operator. -/
noncomputable section
open Finset ComplexConjugate ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Physical
open PrimitiveRows Quartic Separate.Windows

theorem raw_cast (z:ℝ):((rawR z).re:ℂ)=rawR z:=Complex.ext rfl ((Complex.ofReal_im _).trans (rawR_real z).symm)

def dualScale (M:ℝ) (e h b:ℕ):ℝ:=(h:ℝ)*Real.sqrt ((b:ℝ)*M/e)
def directScale (M:ℝ) (g h b:ℕ):ℝ:=(g:ℝ)*h*Real.sqrt ((b:ℝ)/M)

theorem dual_argument {M:ℝ} (mp:0<M) {e h b i j:ℕ} (ep:0<e) (hp:0<h) (bp:0<b) (ip:0 < i) (jp:0<j):
    Real.log (Real.sqrt ((b:ℝ)/scale (i*j) M e)*h)=
      Real.log (dualScale M e h b)+(-1/2)*Real.log i+(-1/2)*Real.log j:=by
  have e':0<(e:ℝ):=by exact_mod_cast ep
  have h':0<(h:ℝ):=by exact_mod_cast hp
  have b':0<(b:ℝ):=by exact_mod_cast bp
  have i':0<(i:ℝ):=by exact_mod_cast ip
  have j':0<(j:ℝ):=by exact_mod_cast jp
  unfold scale dualScale;push_cast
  rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' h'.ne',
    Real.log_sqrt (by positivity),Real.log_div b'.ne' (by positivity),
    Real.log_div (mul_ne_zero i'.ne' j'.ne') (div_ne_zero mp.ne' e'.ne'),
    Real.log_mul i'.ne' j'.ne',Real.log_div mp.ne' e'.ne',
    Real.log_mul h'.ne' (Real.sqrt_pos.mpr (by positivity)).ne',Real.log_sqrt (by positivity),
    Real.log_div (mul_ne_zero b'.ne' mp.ne') e'.ne',Real.log_mul b'.ne' mp.ne']
  ring

theorem complex_ch_mul {i j:ℕ} (ip:i≠0) (jp:j≠0) (e:ℕ):((ch (i*j) e:ℝ):ℂ)=symbol e i*symbol e j:=by
  simp only [symbol,ch,jacobiSym.mul_right' _ ip jp,Int.cast_mul,Complex.ofReal_mul,Complex.ofReal_intCast]

theorem dual_point {M:ℝ} (mp:0<M) {e h b i j:ℕ} (ep:0<e) (hp:0<h) (bp:0<b) (ip:0 < i) (jp:0<j)
    (a c:ℕ→ℂ):
    a i*c j*((coef (i*j) M e*ch (i*j) b*(μ h:ℝ)*
      (rawR (Real.log (Real.sqrt ((b:ℝ)/scale (i*j) M e)*h))).re:ℝ):ℂ)=
    ((μ e:ℂ)*(M:ℂ)/e*(μ h:ℂ))*((halfColumn (twistColumn e a) i*halfColumn (twistColumn e c) j*
      symbol b (i*j))*rawR (Real.log (dualScale M e h b)+(-1/2)*Real.log i+(-1/2)*Real.log j)):=by
  rw [dual_argument mp ep hp bp ip jp,coef]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,raw_cast,
    complex_ch_mul ip.ne' jp.ne',halfColumn,twistColumn,←symbol_cast]
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul]
  rw [show symbol b (i*j)=symbol b i*symbol b j from (symbol_cast b _).trans (complex_ch_mul ip.ne' jp.ne' b)]
  ring

theorem direct_point {M:ℝ} (g h b i j:ℕ) (a c:ℕ→ℂ):
    a i*c j*((ch (i*j) b*(μ g:ℝ)*(μ h:ℝ)*
      (rawR (Real.log (Real.sqrt ((b:ℝ)/M)*(g*h:ℕ)))).re:ℝ):ℂ)=
      ((μ g:ℂ)*(μ h:ℂ))*((a i*c j*symbol b (i*j))*rawR (Real.log (directScale M g h b)+0*Real.log i+0*Real.log j)):=by
  have eq:Real.sqrt ((b:ℝ)/M)*(g*h:ℕ)=directScale M g h b:=by unfold directScale;push_cast;ring
  rw [eq];simp only [Complex.ofReal_mul,Complex.ofReal_intCast,←symbol_cast,raw_cast,zero_mul,add_zero];ring

end QuadraticLargeSieve.HeathBrownDyadic.Physical
