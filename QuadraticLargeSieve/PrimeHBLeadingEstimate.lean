import QuadraticLargeSieve.PrimeHBLeadingSector
import QuadraticLargeSieve.PrimeHBLargeGCDDivisors

/-! The complete normalized high main term on the actual common-divisor
sector. The power loss can be arbitrarily small. -/
noncomputable section
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading
open PrimitiveRows

private theorem tau_le_square (n:ℕ):Wide.τ n≤Wide.τ n^2:=by
  unfold Wide.τ;exact_mod_cast (Nat.le_self_pow (by decide:2≠0) n.divisors.card)

theorem main_explicit {ξ δ:ℝ} (xi:1≤ξ) (grow:Growth ξ) (del:0<δ):
    ∃C:ℝ,0<C ∧ ∀{M x:ℝ} {d K:ℕ},0<M→1≤x→0<d→(d:ℝ)<x→0<K→∀a:ℕ→ℂ,
    let H:=⌊2*x⌋₊
    let U:=d^2*K
    |Physical.form (Wide.columns x) d a (fun Q=>pairMain d Q M K)|≤
      C*(d:ℝ)^δ*(H:ℝ)^δ*((U:ℝ)*H)^δ*(√M/√K)*((H:ℝ)+(U:ℝ)^ξ)*normSq (Wide.columns x) a := by
  obtain ⟨A,ap,op⟩:=odd_operator_rows xi grow del
  obtain ⟨V,vp,tau⟩:=Wide.divisor_power del
  let C:=4*(1+|quartMass|)*A*V^2
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M x d K mp x1 dp dx kp a
  let H:=⌊2*x⌋₊
  let U:=d^2*K
  let S:=Physical.sectorCols (Wide.columns x) d
  let b:=densityCoeff d a
  let E:=A*((U:ℝ)*H)^δ*((H:ℝ)+(U:ℝ)^ξ)
  have en:0≤E:=by dsimp [E];positivity
  have sub:S⊆oddSquarefree H:=sector_subset dp dx
  have hp:0<H:=Nat.floor_pos.mpr (by linarith)
  have up:0<U:=Nat.mul_pos (pow_pos dp _) kp
  have supp:∀T⊆oddSquarefree H,∀c:ℕ→ℂ,normSq (oddSquarefree (d^2*K)) (transpose T c)≤E*normSq T c:=op U H up hp
  have col: (∑i∈S,Wide.τ i*‖b i‖^2)≤V*(H:ℝ)^δ*normSq (Wide.columns x) a:=by
    apply LE.le.trans _ (mul_le_mul_of_nonneg_left (density_energy dp dx a) (by positivity:0≤V*(H:ℝ)^δ))
    change _≤V*(H:ℝ)^δ*(∑i∈S,‖b i‖^2)
    rw [mul_sum];apply sum_le_sum;intro i hi;apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have mem:=metadata (sub hi)
    exact (tau_le_square i).trans ((tau i mem.2.2.2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast mem.2.1) del.le) vp.le))
  change |Physical.form _ _ _ _|≤C*(d:ℝ)^δ*(H:ℝ)^δ*((U:ℝ)*H)^δ*(√M/√K)*((H:ℝ)+(U:ℝ)^ξ)*_
  have massnn:=energy_nonneg (Wide.columns x) a
  rcases S.eq_empty_or_nonempty with z|hz
  · rw [Physical.form];change |∑i∈S,_|≤_;rw [z,sum_empty,abs_zero];dsimp [C];positivity
  obtain ⟨i,hi⟩:=hz
  have sd:Squarefree d:=((Wide.mem_columns ((Nat.cast_nonneg d).trans dx.le)).mp (Physical.columns_inputs dp dx hi).2.2.2.2).2.2.of_mul_left
  rw [sector_gram dp dx mp,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have bd:=weighted_gram sd kp sub en supp b
  apply (mul_le_mul_of_nonneg_left bd (by positivity:0≤|quartMass| * √M)).trans
  have tauD:4*Wide.τ d^2/√(K:ℝ)*E≤4*(V*(d:ℝ)^δ)/√(K:ℝ)*E:=by gcongr;exact tau d sd
  apply (mul_le_mul_of_nonneg_left (mul_le_mul tauD col (sum_nonneg (fun _ _=>mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (by positivity)) (by positivity:0≤|quartMass| * √M)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg M))
      (by positivity:0≤4*(V*(d:ℝ)^δ)/√(K:ℝ)*E*(V*(H:ℝ)^δ*normSq (Wide.columns x) a))).trans_eq
  dsimp only [C,E];ring

theorem main_sector {ξ ε:ℝ} (xi:1≤ξ) (xi2:ξ≤2) (grow:Growth ξ) (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀{M x:ℝ} {d K:ℕ},1≤x→x≤M→0<d→(d:ℝ)<x→0<K→(K:ℝ)≤M→∀a:ℕ→ℂ,
    |Physical.form (Wide.columns x) d a (fun Q=>pairMain d Q M K)|≤
      C*(d:ℝ)^4*(M*x)^ε*(√M*(K:ℝ)^(ξ-1/2)+√M*x/√K)*normSq (Wide.columns x) a := by
  let δ:=ε/4
  have del:0<δ:=by dsimp [δ];positivity
  obtain ⟨C,cp,main⟩:=main_explicit xi grow del
  refine ⟨2*C*(2:ℝ)^δ*(2:ℝ)^δ,by positivity,?_⟩
  intro M x d K x1 xm dp dx kp kM a
  let Z:=M*x
  let U:=d^2*K
  let H:=⌊2*x⌋₊
  have m1:1≤M:=x1.trans xm
  have x0:0<x:=zero_lt_one.trans_le x1
  have mp:0<M:=zero_lt_one.trans_le m1
  have zpos:0<Z:=mul_pos mp x0
  have dr:1≤(d:ℝ):=by exact_mod_cast dp
  have kpos:0<(K:ℝ):=by exact_mod_cast kp
  have hH:(H:ℝ)≤2*x:=Nat.floor_le (by linarith)
  have xZ:x≤Z:=le_mul_of_one_le_left x0.le m1
  have Dz:(d:ℝ)≤Z:=dx.le.trans xZ
  have Dz2:(d:ℝ)^2≤Z:=by dsimp [Z];rw [sq];exact mul_le_mul (dx.le.trans xm) dx.le (by positivity) mp.le
  have uge:(U:ℝ)=(d:ℝ)^2*K:=by dsimp [U];push_cast;rfl
  have rz:(U:ℝ)*H≤2*Z^2:=by
    rw [uge];apply (mul_le_mul (mul_le_mul Dz2 kM (by positivity) zpos.le) hH (by positivity) (by positivity)).trans_eq
    dsimp [Z];ring
  have hp:(H:ℝ)^δ≤(2:ℝ)^δ*Z^δ:=by
    rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) zpos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hH.trans (by gcongr)) del.le
  have up:((U:ℝ)*H)^δ≤(2:ℝ)^δ*(Z^δ)^2:=by
    rw [←Real.rpow_natCast (Z^δ) 2,←Real.rpow_mul zpos.le, mul_comm δ,Real.rpow_mul zpos.le,Real.rpow_natCast,
      ←Real.mul_rpow (by norm_num:0≤(2:ℝ)) (sq_nonneg Z)]
    exact Real.rpow_le_rpow (by positivity) rz del.le
  have d4:(d:ℝ)^ξ*(d:ℝ)^ξ≤(d:ℝ)^4:=by
    have h:=Real.rpow_le_rpow_of_exponent_le dr xi2
    rw [Real.rpow_two] at h;exact (mul_le_mul h h (by positivity) (sq_nonneg _)).trans_eq (by ring)
  have uw:(U:ℝ)^ξ≤(d:ℝ)^4*(K:ℝ)^ξ:=by
    rw [uge,Real.mul_rpow (sq_nonneg _) kpos.le,sq,Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right d4 (by positivity)
  have w:(H:ℝ)+(U:ℝ)^ξ≤2*(d:ℝ)^4*(x+(K:ℝ)^ξ):=by
    apply (add_le_add hH uw).trans
    have a4:1≤(d:ℝ)^4:=one_le_pow₀ dr
    nlinarith only [mul_le_mul_of_nonneg_right a4 x0.le,mul_nonneg (by positivity:0≤(d:ℝ)^4) (by positivity:0≤(K:ℝ)^ξ)]
  have power:(Z^δ)^4=Z^ε:=by rw [←Real.rpow_natCast,←Real.rpow_mul zpos.le];congr 1;dsimp [δ];ring
  have ufrac:(√M/√(K:ℝ))*(x+(K:ℝ)^ξ)=√M*(K:ℝ)^(ξ-1/2)+√M*x/√K:=by
    rw [Real.rpow_sub kpos,←Real.sqrt_eq_rpow];ring
  apply (main mp x1 dp dx kp a).trans
  change C*(d:ℝ)^δ*(H:ℝ)^δ*((U:ℝ)*H)^δ*(√M/√(K:ℝ))*((H:ℝ)+(U:ℝ)^ξ)*_≤_
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
  have ds:=Real.rpow_le_rpow (Nat.cast_nonneg d) Dz del.le
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ds cp.le) hp (by positivity) (by positivity)) up (by positivity) (by positivity)) (by positivity:0≤√M/√(K:ℝ))) w (by positivity) (by positivity)).trans_eq
  change _=2*C*2^δ*2^δ*(d:ℝ)^4*Z^ε*_
  rw [←power,←ufrac];ring

end QuadraticLargeSieve.HeathBrownDyadic.Leading
