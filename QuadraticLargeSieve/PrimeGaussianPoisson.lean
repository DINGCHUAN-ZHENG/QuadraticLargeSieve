import QuadraticLargeSieve.PrimePositivePoisson
import QuadraticLargeSieve.PrimeQuarticCoprime

/-! Explicit Gaussian quadratic Poisson summation at every positive real
scale. The transformed scale is exactly pq/M. -/
noncomputable section
open Finset Function Filter Set Complex
namespace QuadraticLargeSieve.HeathBrownDyadic

def G (M:ℝ) (x:ℝ):ℝ:=Real.exp (-Real.pi*(x/M)^2)

theorem G_summable {M:ℝ} (m:0<M):Summable (fun n:ℤ=>G M n):=by
  have b:0<(M^2)⁻¹:=by positivity
  have e:=summable_pow_mul_jacobiTheta₂_term_bound 0 b 0
  simp only [pow_zero,one_mul,mul_zero,zero_mul,sub_zero] at e
  apply e.congr; intro n;unfold G;congr 1;ring

theorem gaussian_periodic {N:ℕ} [NeZero N] (h:ZMod N→ℂ) {M:ℝ} (m:0<M):
    (∑'n:ℤ,h (n:ZMod N)*(G M n:ℂ))=
      (M/N:ℂ)*∑'k:ℤ,ZMod.dft h (-(k:ZMod N))*(G (N/M) k:ℂ):=by
  have np : 0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  have r:0<(N:ℝ)/M:=div_pos np m
  let R:ℝ:=N/M
  have H (u:ℝ) (hu:0<u) : Summable (fun n:ℤ=>h (n:ZMod N)*(G u n:ℂ)):=by
    apply Summable.of_norm_bounded ((G_summable hu).mul_left (∑j:ZMod N,‖h j‖))
    intro k;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<G u k from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _=>norm_nonneg _) (mem_univ (k:ZMod N))) (Real.exp_pos _).le
  have phase (j:ZMod N) (k:ℤ) :
      fourier k (((j.val:ℝ)/N:ℝ):UnitAddCircle)=ZMod.stdAddChar (j*(k:ZMod N)):=by
    have eq : j*(k:ZMod N)=(((j.val:ℤ)*k:ℤ):ZMod N):=by push_cast;rw [ZMod.natCast_zmod_val]
    rw [eq,ZMod.stdAddChar_coe,fourier_coe_apply];push_cast;congr 1;ring
  have shift (j:ZMod N): (∑'k:ℤ,(G M (((j.val:ℤ)+N*k:ℤ):ℝ):ℂ))=
      (M/N:ℂ)*(∑'k:ℤ,(G R k:ℂ)*ZMod.stdAddChar (j*(k:ZMod N))):=by
    have nr:(N:ℂ)≠0:=by exact_mod_cast np.ne'
    have mr:(M:ℂ)≠0:=by exact_mod_cast m.ne'
    have e:=gaussian_translate (R^2) (sq_pos_of_pos r) ((j.val:ℝ)/N)
    rw [Real.sqrt_sq r.le] at e
    simp only [phase] at e
    have g1 (k:ℤ) : (G M (((j.val:ℤ)+N*k:ℤ):ℝ):ℂ)=
        Complex.exp (-↑Real.pi*((R^2:ℝ):ℂ)*(((j.val:ℝ)/N+k:ℝ):ℂ)^2):=by
      unfold G R;push_cast;congr 1;field_simp
    have g2 (k:ℤ) : (G R k:ℂ)=Complex.exp (-↑Real.pi/((R^2:ℝ):ℂ)*(k:ℂ)^2):=by
      unfold G;push_cast;congr 1;ring
    simp_rw [g1,g2,←e];dsimp [R];push_cast
    field_simp
  have mod (j:ZMod N) (k:ℤ):(((j.val:ℤ)+N*k:ℤ):ZMod N)=j:=(ZMod.intCast_eq_iff N _ j).mpr ⟨k,rfl⟩
  have hs (j:ZMod N):Summable (fun k:ℤ=>h j*((G R k:ℂ)*ZMod.stdAddChar (j*(k:ZMod N)))):=by
    apply Summable.mul_left;apply Summable.of_norm_bounded (G_summable r)
    intro k;rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<G R k from Real.exp_pos _)]
  rw [sum_int_residues (H M m) N]
  simp only [mod,tsum_mul_left,shift]
  calc _=(M/N:ℂ)*∑j:ZMod N,∑'k:ℤ,h j*((G R k:ℂ)*ZMod.stdAddChar (j*(k:ZMod N))):=by
         rw [mul_sum];apply sum_congr rfl;intro j _;rw [tsum_mul_left];ring
       _=_:=by
         rw [←Summable.tsum_finsetSum (fun j _=>hs j)]
         congr 1;apply tsum_congr;intro k;rw [ZMod.dft_apply,sum_mul]
         apply sum_congr rfl;intro j _;simp only [mul_neg,neg_neg,smul_eq_mul];ring

def J (p q:ℕ) (n:ℤ):ℝ:=(jacobiSym n p:ℝ)*(jacobiSym n q:ℝ)

theorem gaussian_pair {p q:ℕ} [Fact p.Prime] [Fact q.Prime] (cop:p.Coprime q)
    (hp:p%4=1) (hq:q%4=1) {M:ℝ} (m:0<M) :
    (∑'n:ℤ,J p q n*G M n)=
      M/Real.sqrt ((p:ℝ)*q) * ∑'k:ℤ,J p q k*G ((p:ℝ)*q/M) k := by
  have e:=gaussian_periodic (jacobiProduct cop) m
  have neg {u:ℕ} (h:u%4=1) (k:ℤ) : jacobiSym (-k) u=jacobiSym k u:=by
    rw [jacobiSym.neg k (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_one_mod_four h,one_mul]
  have freq (k:ℤ) : ZMod.dft (jacobiProduct cop) (-(k:ZMod (p*q)))=
      (Real.sqrt ((p:ℝ)*q):ℂ)*(J p q k:ℂ):=by
    rw [fourier_product cop (by omega) (by omega),←Int.cast_neg,jacobiProduct_int,neg hp,neg hq,
      gauss_factors cop hp hq,localGauss_positive hp,localGauss_positive hq,
      Real.sqrt_mul (Nat.cast_nonneg p)]
    unfold J;push_cast;ring
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_div]
  simp only [jacobiProduct_int,freq,Nat.cast_mul] at e
  have Q:0<(p:ℝ)*q:=mul_pos (by exact_mod_cast (Fact.out:p.Prime).pos) (by exact_mod_cast (Fact.out:q.Prime).pos)
  have rt:=congrArg (fun x:ℝ=>(x:ℂ)) (Real.sq_sqrt Q.le)
  push_cast at rt
  have n:(Real.sqrt ((p:ℝ)*q):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr Q).ne'
  have coeff:(M:ℂ)/((p:ℂ)*q)*(Real.sqrt ((p:ℝ)*q):ℂ)=M/(Real.sqrt ((p:ℝ)*q):ℂ):=by
    rw [←rt];generalize (Real.sqrt ((p:ℝ)*q):ℂ)=v at n ⊢
    field_simp [n]
  have collect : (∑'k:ℤ,(Real.sqrt ((p:ℝ)*q):ℂ)*(J p q k:ℂ)*(G ((p:ℝ)*q/M) k:ℂ))=
      (Real.sqrt ((p:ℝ)*q):ℂ)*∑'k:ℤ,(J p q k:ℂ)*(G ((p:ℝ)*q/M) k:ℂ):=by
    rw [←tsum_mul_left];apply tsum_congr;intro k;ring
  rw [collect,←mul_assoc,coeff] at e
  simpa only [J,Complex.ofReal_intCast,Complex.ofReal_mul] using e

end QuadraticLargeSieve.HeathBrownDyadic
