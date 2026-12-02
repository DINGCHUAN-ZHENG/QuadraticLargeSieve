import QuadraticLargeSieve.PrimeGaussCusp
/-! A concrete word in S and T² carrying the rational cusp 2/(4k+1)
to infinity, including all three principal square-root factors. -/
noncomputable section
open Finset Function Filter Complex
open scoped Topology Real UpperHalfPlane
namespace QuadraticLargeSieve.HeathBrownDyadic

def mid (k:ℕ) (z:ℂ) := -z⁻¹+2*(k:ℂ)
def near (k:ℕ) (z:ℂ) := -(mid k z)⁻¹-2
def far (k:ℕ) (z:ℂ) := -(near k z)⁻¹
def factor (z:ℂ) := (-I*z)^(1/2:ℂ)

theorem modular_word (k:ℕ) {z:ℂ} (h:0<z.im):
    jacobiTheta (far k z)=factor (near k z)*factor (mid k z)*factor z*jacobiTheta z:=by
  have S (v:ℂ) (hv:0<v.im) : jacobiTheta (-v⁻¹)=factor v*jacobiTheta v:=by
    simpa only [UpperHalfPlane.modular_S_smul,UpperHalfPlane.coe_mk,inv_neg,factor] using jacobiTheta_S_smul (⟨v,hv⟩:ℍ)
  have Spos (v:ℂ) (hv:0<v.im):0<(-v⁻¹).im:=by
    simpa only [inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos (⟨v,hv⟩:ℍ)
  have vpos : 0<(mid k z).im:=by simpa [mid] using Spos z h
  have wpos : 0<(near k z).im:=by simpa [near] using Spos (mid k z) vpos
  have period : Periodic jacobiTheta 2:=fun t=>by simpa [add_comm] using jacobiTheta_two_add t
  have v : jacobiTheta (mid k z)=jacobiTheta (-z⁻¹):=by simpa [mid,mul_comm] using period.nat_mul k (-z⁻¹)
  have w : jacobiTheta (near k z)=jacobiTheta (-(mid k z)⁻¹):=period.sub_eq _
  rw [far,S _ wpos,w,S _ vpos,v,S _ h];ring

theorem cusp_tau_pos {P T:ℝ} (hT:0<T):0<(tau P T).im:=by
  have eq : tau P T= ((2/P:ℝ):ℂ)+((T^2)⁻¹:ℝ)*I:=by unfold tau;push_cast;ring
  rw [eq];simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.I_re,zero_mul,mul_one,add_zero,zero_add]
  exact inv_pos.mpr (sq_pos_of_pos hT)

theorem cusp_coordinates {P k:ℕ} (pk:P=4*k+1) {T:ℝ} (t:0<T) :
    far k (tau P T)=((2*k/P:ℝ):ℂ)+((T^2/P^2:ℝ):ℂ)*I ∧
    (T:ℂ)^2*(-I*near k (tau P T))=(P:ℂ)^2/(1-(2*(k:ℂ)*P*I)/(T:ℂ)^2):=by
  have pr : 0<P:=by omega
  have pn : (P:ℂ)≠0:=by exact_mod_cast pr.ne'
  have tn : (T:ℂ)≠0:=by exact_mod_cast t.ne'
  have Pk : (P:ℂ)=4*(k:ℂ)+1:=by exact_mod_cast pk
  let z:=tau P T
  have zp : 0<z.im:=cusp_tau_pos t
  have zn : z≠0:=fun e=>by rw [e,zero_im] at zp;exact (lt_irrefl _ zp)
  let d:=1-2*(k:ℂ)*z
  have dz:d≠0:=by
    intro e
    have eq:2*(k:ℂ)*z=1:=by linear_combination -e
    by_cases kz:k=0
    · simp [kz] at eq
    · have hh:=congrArg Complex.im eq
      simp only [Complex.mul_im,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,
        Complex.mul_re,zero_mul,mul_zero,sub_zero,add_zero,Complex.one_im] at hh
      have kp:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero kz
      nlinarith [mul_pos kp zp]
  have md : mid k z= -d/z:=by unfold mid d;field_simp;ring
  have dd : d=(1-(2*(k:ℂ)*P*I)/(T:ℂ)^2)/P:=by
    unfold d z tau;push_cast;field_simp [pn,tn];rw [Pk];ring
  have wn : near k z=(P:ℂ)*I/((T:ℂ)^2*d):=by
    rw [near,md,inv_div,div_neg,neg_neg]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ tn) dz)).mpr
    field_simp [dz];unfold d z tau;push_cast
    field_simp [pn,tn];rw [Pk];ring
  constructor
  · rw [far,wn,inv_div];push_cast
    rw [←neg_div]
    apply (div_eq_iff (mul_ne_zero pn I_ne_zero)).mpr
    unfold d z tau;push_cast
    field_simp [pn,tn];ring_nf;rw [I_sq];rw [Pk];ring
  · calc
      _ = (P:ℂ)/d:=by rw [wn];field_simp [tn,dz];ring_nf;rw [I_sq];ring
      _ = _:=by rw [dd,div_div_eq_mul_div];ring
end QuadraticLargeSieve.HeathBrownDyadic
