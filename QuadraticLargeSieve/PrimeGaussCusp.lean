import QuadraticLargeSieve.PrimeGaussianLimit
/-! The rational cusp of Jacobi's theta series, evaluated directly in
residue classes, with its finite quadratic Gauss sum. -/
noncomputable section
open Finset Function Filter Asymptotics Complex
open scoped Topology Real
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem square_push {F:Type*} [Field F] [Fintype F] [DecidableEq F] (odd:ringChar F≠2) (w:F→ℂ) :
    (∑x:F,w (x^2))=∑t:F,(cχ t+1)*w t := by
  classical
  have card (t:F) : (((univ.filter (fun x:F=>x^2=t)).card:ℕ):ℂ)=cχ t+1:=by
    have e:=quadraticChar_card_sqrts odd t
    simp only [Set.toFinset_setOf] at e;unfold cχ;exact_mod_cast e
  calc _=∑x:F,∑t:F,if t=x^2 then w t else 0:=by simp
       _=∑t:F,∑x:F,if x^2=t then w t else 0:=by rw [sum_comm];simp only [eq_comm]
       _=_:=by apply sum_congr rfl;intro t _;rw [←sum_filter,sum_const,nsmul_eq_mul,card]

theorem chirp_eq_gauss {p:ℕ} [Fact p.Prime] (hp:p%4=1) :
    (∑r:ZMod p,ZMod.stdAddChar (r^2))=localGauss p:=by
  have odd : ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n];omega
  have ev (x:ZMod p):cχ (-x)=cχ x:=by
    rw [←neg_one_mul x,cχ,map_mul,quadraticChar_neg_one odd,ZMod.card,ZMod.χ₄_nat_one_mod_four hp,one_mul];rfl
  have z:∑x:ZMod p,ZMod.stdAddChar x=0:=by
    have ha:=AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (one_ne_zero (α:=ZMod p)))
    simpa [AddChar.mulShift_apply] using ha
  rw [square_push odd];simp only [add_mul,one_mul,sum_add_distrib,z,add_zero]
  unfold localGauss;rw [ZMod.dft_apply,←Equiv.sum_comp (Equiv.neg (ZMod p)) (fun j=>ZMod.stdAddChar (-(j*1)) • cχ j)]
  simp only [Equiv.neg_apply,mul_one,neg_neg,smul_eq_mul,ev];exact sum_congr rfl (fun _ _=>mul_comm ..)

def tau (P T:ℝ):ℂ:=2/(P:ℂ)+I/(T:ℂ)^2

theorem theta_residue {p:ℕ} [NeZero p] (T:ℝ) (hT:0<T):
    jacobiTheta (tau p T)=∑j:ZMod p,ZMod.stdAddChar (j^2)*
      ∑'k:ℤ,Complex.exp (-↑Real.pi/(((T/(p:ℝ):ℝ):ℂ)^2)*(((j.val:ℝ)/p+k:ℝ):ℂ)^2):=by
  have pr : 0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have nz : (p:ℂ)≠0:=by exact_mod_cast pr.ne'
  have tnz : (T:ℂ)≠0:=by exact_mod_cast hT.ne'
  have pos : 0<(tau p T).im:=by
    have hz : tau p T= ((2/p:ℝ):ℂ)+((T^2)⁻¹:ℝ)*I:=by unfold tau;push_cast;ring
    rw [hz];simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_one,add_zero,zero_add];exact inv_pos.mpr (sq_pos_of_pos hT)
  have ss:=hasSum_jacobiTheta₂_term 0 pos
  simp only [jacobiTheta₂_term,mul_zero,zero_add] at ss
  rw [jacobiTheta,sum_int_residues ss.summable p]
  apply sum_congr rfl;intro j _;rw [←tsum_mul_left];apply tsum_congr;intro k
  let l:ℤ:=j.val+p*k
  have cast:(l:ZMod p)=j:=(ZMod.intCast_eq_iff p _ j).mpr ⟨k,rfl⟩
  have ang:ZMod.stdAddChar (j^2)=Complex.exp (2*Real.pi*I*((l:ℂ)^2)/p):=by
    rw [←cast,←Int.cast_pow,ZMod.stdAddChar_coe,Int.cast_pow]
  rw [ang,←Complex.exp_add]
  congr 1;unfold tau l;push_cast;field_simp [nz,tnz];ring_nf;rw [I_sq];ring

def chirp (p:ℕ) [NeZero p]:ℂ:=∑j:ZMod p,ZMod.stdAddChar (j^2)

theorem theta_chirp_limit (p:ℕ) [NeZero p]:
    Tendsto (fun T:ℝ=>(T:ℂ)⁻¹*jacobiTheta (tau p T)) atTop (𝓝 (chirp p/(p:ℂ))) := by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have nz:(p:ℂ)≠0:=by exact_mod_cast pp.ne'
  have ht:Tendsto (fun T:ℝ=>T/p) atTop atTop:=tendsto_id.atTop_div_const pp
  have L:=tendsto_finsetSum (univ:Finset (ZMod p)) (fun j _=>
    ((gaussian_lattice_limit ((j.val:ℝ)/p)).comp ht).const_mul (ZMod.stdAddChar (j^2)/(p:ℂ)))
  simp only [mul_one,←sum_div] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [theta_residue T hT,mul_sum];apply sum_congr rfl;intro j _
  dsimp only [Function.comp_apply];push_cast;field_simp [nz,(show (T:ℂ)≠0 by exact_mod_cast hT.ne')]

theorem theta_residue_limit {p:ℕ} [Fact p.Prime] (hp:p%4=1):
    Tendsto (fun T:ℝ=>(T:ℂ)⁻¹*jacobiTheta (tau p T)) atTop (𝓝 (localGauss p/(p:ℂ))) := by
  simpa only [chirp,chirp_eq_gauss hp] using theta_chirp_limit p
end QuadraticLargeSieve.HeathBrownDyadic
