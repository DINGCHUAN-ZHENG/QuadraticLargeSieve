import QuadraticLargeSieve.PrimeHeathBrownIteration
/-! Freezing N and choosing an integer kernel cutoff in the recursive
estimate. The two easy regimes are treated without rounding this cutoff. -/
noncomputable section
open Real
namespace QuadraticLargeSieve.HeathBrownDyadic

/-- The anisotropic monomial is exactly the normally unequally-scaled
term arising at K = N²/M. -/
theorem balanced_power {M N ξ:ℝ} (mp:0<M) (np:0<N) :
    √M*(N^2/M)^(ξ-1/2) = M^(1-ξ)*N^(2*ξ-1) := by
  let a:=ξ-1/2
  rw [Real.sqrt_eq_rpow,Real.div_rpow (sq_nonneg _) mp.le,
    show N^2=(N^(2:ℝ)) by rw [Real.rpow_two],←Real.rpow_mul np.le]
  rw [show 2*(ξ-1/2)=2*ξ-1 by ring]
  calc _=(M^(1/2:ℝ)/M^(ξ-1/2))*N^(2*ξ-1) := by ring
       _=_:=by rw [←Real.rpow_sub mp];ring_nf

theorem near_diagonal_power {M N t ξ:ℝ} (mp:0<M) (np:0<N) (ht:1≤t)
    (lo:1≤ξ) (hi:ξ≤2) (near:M≤4*N*t) :
    N^ξ≤4*t*(M^(1-ξ)*N^(2*ξ-1)) := by
  have p:0≤ξ-1:=by linarith
  have t1:1≤4*t:=by linarith
  have l:(M/N)^(ξ-1)≤4*t:=by
    calc _≤(4*t)^(ξ-1) := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ np).mpr (by linarith)) p
         _≤(4*t)^((1:ℝ)):=Real.rpow_le_rpow_of_exponent_le t1 (by linarith)
         _=_:=Real.rpow_one _
  have eq:N^ξ=(M^(1-ξ)*N^(2*ξ-1))*(M/N)^(ξ-1) := by
    rw [Real.div_rpow mp.le np.le]
    have m:M^(1-ξ)*M^(ξ-1)=1:=by rw [←Real.rpow_add mp];ring_nf;simp
    have n:N^(2*ξ-1)/N^(ξ-1)=N^ξ:=by rw [←Real.rpow_sub np];congr 1;ring
    calc _= (M^(1-ξ)*M^(ξ-1))*(N^(2*ξ-1)/N^(ξ-1)) := by rw [m,n,one_mul]
         _=_:=by ring
  rw [eq,mul_comm (M^(1-ξ)*N^(2*ξ-1))];exact mul_le_mul_of_nonneg_right l (by positivity)

theorem choose_kernel {M N t:ℝ} (mp:0<M) (np:0<N) (large:M≤N^2)
    (ht:1≤t) (admissible:4*N*t≤M) :
    ∃K:ℕ, N^2/M*t < K ∧ (K:ℝ)≤3*(N^2/M*t) ∧
      (K:ℝ)≤M/(2*t) := by
  let q:=N^2/M*t
  have base:1≤N^2/M:=(one_le_div mp).mpr large
  have q1:1≤q:=one_le_mul_of_one_le_of_one_le base ht
  have qp:0<q:=by linarith
  change ∃K:ℕ,q<K ∧ (K:ℝ)≤3*q ∧ _
  refine ⟨⌈2*q⌉₊,(by linarith [Nat.le_ceil (2*q)]),?_,?_⟩
  · exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  · have u:(⌈2*q⌉₊:ℝ)≤3*q:=(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    apply u.trans
    apply (le_div_iff₀ (by linarith)).mpr
    dsimp [q]
    rw [div_mul_eq_mul_div, mul_div_assoc',div_mul_eq_mul_div]
    apply (div_le_iff₀ mp).mpr
    nlinarith only [sq_le_sq₀ (by positivity) mp.le |>.mpr admissible, sq_nonneg (N*t)]

theorem optimized_error {M N t ξ:ℝ} (mp:0<M) (np:0<N) (ht:1≤t)
    (lo:1≤ξ) (hi:ξ≤2) (nM:N≤M) {K:ℕ}
    (kl:N^2/M*t≤K) (kh:(K:ℝ)≤3*(N^2/M*t)) :
    M+N+√M*(K:ℝ)^(ξ-1/2)+√M*N/√(K:ℝ) ≤
      12*t^2*(M+M^(1-ξ)*N^(2*ξ-1)) := by
  let a:=ξ-1/2
  have aa:0≤a:=by dsimp [a]; linarith
  have a2:a≤2:=by dsimp [a];linarith
  have U:0<N^2/M:=by positivity
  have kp:0<(K:ℝ):=(U.trans_le (le_mul_of_one_le_right U.le ht)).trans_le kl
  have q:((K:ℝ)^a) ≤ (3*t)^2*(N^2/M)^a:=by
    calc _ ≤ ((3*t)*(N^2/M))^a := Real.rpow_le_rpow kp.le (by linarith) aa
         _ = (3*t)^a*(N^2/M)^a := Real.mul_rpow (by linarith) U.le
         _ ≤ (3*t)^(2:ℝ)*(N^2/M)^a := mul_le_mul_of_nonneg_right
           (Real.rpow_le_rpow_of_exponent_le (by linarith) a2) (by positivity)
         _ = _ := by rw [Real.rpow_two]
  have z:=mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg M)
  have mid:√M*(K:ℝ)^a≤(3*t)^2*(M^(1-ξ)*N^(2*ξ-1)):=by
    rw [←balanced_power mp np (ξ:=ξ)];convert z using 1 <;> ring
  have v:N^2/M≤K:=(le_mul_of_one_le_right U.le ht).trans kl
  have d:√M*N/√(K:ℝ)≤M:=by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr kp)).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt mp.le,Real.sq_sqrt kp.le]
    have t:=(div_le_iff₀ mp).mp v
    nlinarith only [mul_le_mul_of_nonneg_left t mp.le]
  have t2:=one_le_pow₀ ht (n:=2)
  have final:0≤M^(1-ξ)*N^(2*ξ-1):=by positivity
  change M+N+√M*(K:ℝ)^a+_≤_
  nlinarith only [nM,mid,d,mp.le, mul_le_mul_of_nonneg_right t2 mp.le, mul_nonneg (sq_nonneg t) final]

end QuadraticLargeSieve.HeathBrownDyadic
