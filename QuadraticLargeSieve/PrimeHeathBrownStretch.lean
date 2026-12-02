import QuadraticLargeSieve.PrimeHeathBrownScales

/-! Arbitrary real target scales for the actual dyadic Jacobi operator. -/
noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem stretch {δ:ℝ} (hd:0<δ):∃A:ℝ,1≤A ∧ ∀M N:ℕ,0<M→0<N→∀T:ℝ,(M:ℝ)≤T→
    ∃L:ℕ,T≤L ∧ (L:ℝ)≤A*T*((M:ℝ)*N)^δ ∧ B M N≤4*B L N:=by
  obtain ⟨D,hD⟩:=exists_nat_one_div_lt hd
  let a:ℕ:=2^(6*D+1)
  have an:1≤(a:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt (by positivity : 0<a))
  refine ⟨5*(a:ℝ),by linarith,?_⟩
  intro M N hM hN T hT
  let Z:ℝ:=(M:ℝ)*N
  have mm:1≤(M:ℝ):=by exact_mod_cast hM
  have nn:1≤(N:ℝ):=by exact_mod_cast hN
  have mp:0<(M:ℝ):=by positivity
  have z:1≤Z:=one_le_mul_of_one_le_of_one_le mm nn
  have exp:1≤Z^δ:=Real.one_le_rpow z hd.le
  let u:=T/M*Z^δ
  have un:1≤u:=one_le_mul_of_one_le_of_one_le ((one_le_div mp).mpr hT) exp
  let K:=⌈4*u⌉₊
  have lo:4*u≤(K:ℝ):=Nat.le_ceil _
  have hi:(K:ℝ)≤5*u:=by dsimp only [K];linarith [Nat.ceil_lt_add_one (show 0≤4*u by linarith)]
  have k:2≤K:=by exact_mod_cast (show 2≤(K:ℝ) by linarith)
  have uf:Z^δ≤u:=le_mul_of_one_le_left (by positivity) ((one_le_div mp).mpr hT)
  have cap:2*max M N<K^(D+1):=by
    have zd:0≤Z:=zero_le_one.trans z
    have dd:0<(D:ℝ)+1:=by positivity
    have H:1≤δ*((D:ℝ)+1):=by linarith only [(div_lt_iff₀ dd).mp hD]
    have q:Z≤(Z^δ)^(D+1):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul zd]
      exact (Real.rpow_one Z).symm.le.trans (Real.rpow_le_rpow_of_exponent_le z (by exact_mod_cast H))
    have four:(4:ℝ)≤4^(D+1):=by simpa using pow_le_pow_right₀ (by norm_num:1≤(4:ℝ)) (show 1≤D+1 by omega)
    have up:4*Z≤(K:ℝ)^(D+1):=calc
      _≤4^(D+1)*(Z^δ)^(D+1):=mul_le_mul four q zd (by positivity)
      _=(4*Z^δ)^(D+1):=(mul_pow ..).symm
      _≤_:=pow_le_pow_left₀ (by positivity) (by linarith only [lo,uf]) _
    have mmz:(M:ℝ)≤Z:=le_mul_of_one_le_right (by positivity) nn
    have nnz:(N:ℝ)≤Z:=le_mul_of_one_le_left (by positivity) mm
    have x:((max M N:ℕ):ℝ)≤Z:=by rw [Nat.cast_max];exact max_le mmz nnz
    exact_mod_cast (show 2*((max M N:ℕ):ℝ)<(K:ℝ)^(D+1) by linarith only [x,up,z])
  obtain ⟨p,_,pK,upper,b⟩:=scale_amplification M N K D k cap
  have q:(K:ℝ)<p:=by exact_mod_cast pK
  have pU:(p:ℝ)≤(a:ℝ)*K:=by exact_mod_cast upper
  have same:u*(M:ℝ)=T*Z^δ:=by dsimp only [u];field_simp
  have upT:T≤u*M:=by rw [same];exact le_mul_of_one_le_right (by linarith) exp
  refine ⟨p*M,?_,?_,b⟩ <;> push_cast
  · exact upT.trans (mul_le_mul_of_nonneg_right (by linarith only [lo,q,un]) mp.le)
  · calc _≤((a:ℝ)*(5*u))*M:=mul_le_mul_of_nonneg_right (pU.trans (mul_le_mul_of_nonneg_left hi (by positivity))) mp.le
         _=5*(a:ℝ)*T*Z^δ:=by linarith only [congrArg (fun x:ℝ=>5*(a:ℝ)*x) same]

end QuadraticLargeSieve.HeathBrownDyadic
