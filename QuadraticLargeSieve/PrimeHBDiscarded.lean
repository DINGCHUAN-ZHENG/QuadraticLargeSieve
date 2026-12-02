import QuadraticLargeSieve.PrimeHBPairRemainder

/-! The discarded transformed Gaussian is uniformly negligible throughout
the actual small-common-divisor range, without a compact-support assumption. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows

theorem discarded_small {η:ℝ} (ep:0<η):∃C:ℝ,0≤C ∧ ∀{M N:ℝ} {K d Q:ℕ},
    1≤N→N≤M→0<d→(d:ℝ)≤N→0<Q→(d:ℝ)^2*Q≤4*N^2→
    N^2/M*(M*N)^η<K→ |discarded d Q M K|≤C/(M*N):=by
  obtain ⟨j,jbig⟩:=exists_nat_gt (5/η)
  have exponent:8≤(2*j:ℕ)*η:=by
    push_cast;have h:=(div_lt_iff₀ ep).mp jbig;linarith
  obtain ⟨A,a,truncate⟩:=gaussian_cutoff j
  let C:ℝ:=16*A*4^(2*j)
  have cn:0≤C:=by dsimp [C];positivity
  refine ⟨C,cn,?_⟩
  intro M N K d Q n nm dp dn qp cap cut
  let Z:=M*N
  have np:0<N:=zero_lt_one.trans_le n
  have mp:0<M:=np.trans_le nm
  have z:1≤Z:=one_le_mul_of_one_le_of_one_le (n.trans nm) n
  have zp:0<Z:=zero_lt_one.trans_le z
  have mz:M≤Z:=le_mul_of_one_le_right mp.le n
  have nz:N≤Z:=le_mul_of_one_le_left np.le (n.trans nm)
  have d1:1≤(d:ℝ):=by exact_mod_cast dp
  have q1:1≤(Q:ℝ):=by exact_mod_cast qp
  have powpos:0<Z^η:=Real.rpow_pos_of_pos zp _
  have kpos:0<(K:ℝ):=lt_trans (show 0<N^2/M*(M*N)^η by positivity) cut
  have kn:0<K:=by exact_mod_cast kpos
  have budget:(Z:ℝ)^8≤(Z^η)^(2*j):=by
    rw [←Real.rpow_natCast Z 8,←Real.rpow_natCast (Z^η),←Real.rpow_mul zp.le]
    apply Real.rpow_le_rpow_of_exponent_le z
    push_cast at exponent ⊢;linarith only [exponent]
  have per (e:ℕ) (he:e∈d.divisors):
      |coef Q M e*(mass Q (scale Q M e)-∑b∈smallCores K,row Q (scale Q M e) b)|≤C/Z^2:=by
    have en:1≤(e:ℝ):=by exact_mod_cast Nat.pos_of_mem_divisors he
    have eco:(e:ℝ)≤d:=by exact_mod_cast Nat.le_of_dvd dp (Nat.dvd_of_mem_divisors he)
    have qq:0<(Q:ℝ):=by positivity
    have eqe:(Q:ℝ)*e≤4*N^2:=by
      have l:(e:ℝ)≤(d:ℝ)^2:=eco.trans (by nlinarith only [d1,sq_nonneg ((d:ℝ)-1)])
      nlinarith only [cap,mul_le_mul_of_nonneg_left l qq.le]
    have sc:scale Q M e=((Q:ℝ)*e)/M:=by unfold scale;field_simp
    have rpos:0<scale Q M e:=by rw [sc];positivity
    have hi:scale Q M e≤4*N^2/M:=by rw [sc];gcongr
    have rZ:scale Q M e≤4*Z^2:=hi.trans ((div_le_self (by positivity) (n.trans nm)).trans (by gcongr))
    have ratio:scale Q M e/K≤4/Z^η:=by
      rw [div_le_div_iff₀ kpos powpos]
      have x:=mul_le_mul_of_nonneg_right hi powpos.le
      change N^2/M*Z^η<_ at cut
      calc _≤4*N^2/M*Z^η:=x
           _=4*(N^2/M*Z^η):=by ring
           _≤_:=mul_le_mul_of_nonneg_left cut.le (by norm_num)
    have coeff:|coef Q M e|≤Z:=by
      have mu:|(μ e:ℝ)|≤1:=by exact_mod_cast (abs_moebius_le_one (n:=e))
      have t:|ch Q e|≤1:=Paley.symbol_abs ..
      have rt:1≤Real.sqrt Q:=by simpa using Real.sqrt_le_sqrt q1
      unfold coef;rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤M/e/Real.sqrt Q by positivity)]
      exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ mu (abs_nonneg _) t)).trans
        ((div_le_self (by positivity) rt).trans ((div_le_self mp.le en).trans mz))
    rw [abs_mul]
    apply (mul_le_mul coeff (truncate qp.ne' kn _ rpos) (abs_nonneg _) zp.le).trans
    have scale2: (scale Q M e)^2≤(4*Z^2)^2:=pow_le_pow_left₀ rpos.le rZ 2
    have rat:(scale Q M e/K)^(2*j)≤(4/Z^η)^(2*j):=pow_le_pow_left₀ (by positivity) ratio _
    calc _≤Z*(A*(4*Z^2)^2*(4/Z^η)^(2*j)):=by gcongr
         _=C*Z^5/(Z^η)^(2*j):=by dsimp [C];rw [div_pow];ring
         _≤C*Z^5/Z^8:=div_le_div_of_nonneg_left (by positivity) (by positivity) budget
         _≤C/Z^2:=by
           rw [div_le_div_iff₀ (by positivity) (by positivity)]
           have zz:Z^7≤Z^8:=pow_le_pow_right₀ z (by decide)
           nlinarith only [mul_le_mul_of_nonneg_left zz cn]
  have sum:=sum_le_sum per
  simp only [sum_const,nsmul_eq_mul] at sum
  apply ((abs_sum_le_sum_abs ..).trans sum).trans
  have sz:((d.divisors.card:ℕ):ℝ)≤Z:=(by exact_mod_cast Nat.card_divisors_le_self d : ((d.divisors.card:ℕ):ℝ)≤d) |>.trans (dn.trans nz)
  exact (mul_le_mul_of_nonneg_right sz (by positivity)).trans_eq (by change Z*(C/Z^2)=C/Z;field_simp)

end QuadraticLargeSieve.HeathBrownDyadic.PrimitiveRows
