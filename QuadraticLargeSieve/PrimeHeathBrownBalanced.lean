import QuadraticLargeSieve.PrimeHeathBrownStretch
import QuadraticLargeSieve.PrimeHeathBrownIteration

/-! The balancing implication of Heath-Brown's Lemma 8. The analytic
hypothesis here is precisely the preceding anisotropic estimate (Lemma 7);
the dilation that moves its two terms into balance is independently proved. -/
noncomputable section
namespace QuadraticLargeSieve.HeathBrownDyadic

def Anisotropic (ξ:ℝ):Prop:=∀δ:ℝ,0<δ→∃C:ℝ,0<C ∧ ∀M N:ℕ,0<M→0<N→
  B M N≤C*((M:ℝ)*N)^δ*((M:ℝ)+(M:ℝ)^(1-ξ)*(N:ℝ)^(2*ξ-1))

theorem balanced_growth {ξ:ℝ} (hx:1<ξ) (input:Anisotropic ξ):Growth (2-1/ξ):=by
  intro ε he
  let δ:=min 1 (ε/5)
  have pos:0<δ:=lt_min zero_lt_one (by positivity)
  have unit:δ≤1:=min_le_left .. 
  have budget:5*δ≤ε:=by linarith only [min_le_right (1:ℝ) (ε/5)]
  obtain ⟨A,ha,expand⟩:=stretch pos
  obtain ⟨C,hc,estimate⟩:=input δ pos
  have ap:0<A:=zero_lt_one.trans_le ha
  refine ⟨8*C*A^δ*A,by positivity,?_⟩
  intro M N pm pn
  let Z:ℝ:=(M:ℝ)*N
  let γ:=2-1/ξ
  let T:=max (M:ℝ) ((N:ℝ)^γ)
  have mm:1≤(M:ℝ):=by exact_mod_cast pm
  have nn:1≤(N:ℝ):=by exact_mod_cast pn
  have nm:0<(N:ℝ):=by positivity
  have z:1≤Z:=one_le_mul_of_one_le_of_one_le mm nn
  have zp:0<Z:=zero_lt_one.trans_le z
  have mz:(M:ℝ)≤Z:=le_mul_of_one_le_right (by positivity) nn
  have nz:(N:ℝ)≤Z:=le_mul_of_one_le_left (by positivity) mm
  have mT:(M:ℝ)≤T:=le_max_left .. 
  have nT:(N:ℝ)^γ≤T:=le_max_right .. 
  have Tpos:0<T:=lt_of_lt_of_le (by positivity:0<(M:ℝ)) mT
  obtain ⟨L,tl,up,control⟩:=expand M N pm pn T mT
  have Lp:0<(L:ℝ):=Tpos.trans_le tl
  have lnat:0<L:=by exact_mod_cast Lp
  have g:γ≤2:=by
    dsimp [γ];have xp:0<ξ:=by linarith
    exact sub_le_self _ (by positivity)
  have zsq:Z≤Z^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr z) zp.le]
  have tz:T≤Z^2:=max_le (mz.trans zsq) ((Real.rpow_le_rpow_of_exponent_le nn g).trans
    (by rw [Real.rpow_two];exact pow_le_pow_left₀ nm.le nz 2))
  have zd:Z^δ≤Z:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le z unit
  have la:(L:ℝ)*N≤A*Z^4:=by
    calc _≤((A*Z^2)*Z)*Z:=mul_le_mul (up.trans (mul_le_mul (mul_le_mul_of_nonneg_left tz ap.le) zd (by positivity) (by positivity))) nz nm.le (by positivity)
         _=_:=by ring
  have ln:((L:ℝ)*N)^δ≤A^δ*Z^(4*δ):=by
    rw [show 4*δ=((4:ℕ):ℝ)*δ by norm_num,Real.rpow_mul zp.le,Real.rpow_natCast,←Real.mul_rpow ap.le (pow_nonneg zp.le 4)]
    exact Real.rpow_le_rpow (by positivity) la pos.le
  have gx:γ*ξ=2*ξ-1:=by dsimp [γ];field_simp [ne_of_gt (by linarith:0<ξ)] <;> ring
  have nPow:(N:ℝ)^(2*ξ-1)≤(L:ℝ)^ξ:=by
    rw [←gx,Real.rpow_mul nm.le];exact Real.rpow_le_rpow (by positivity) (nT.trans tl) (by linarith)
  have balance:(L:ℝ)^(1-ξ)*(N:ℝ)^(2*ξ-1)≤L:=by
    calc _≤(L:ℝ)^(1-ξ)*(L:ℝ)^ξ:=mul_le_mul_of_nonneg_left nPow (by positivity)
         _=_:=by rw [←Real.rpow_add Lp];ring_nf;rw [Real.rpow_one]
  have Tsum:T≤(M:ℝ)+(N:ℝ)^γ:=max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have est: B L N≤(C*(A^δ*Z^(4*δ)))*(2*(A*T*Z^δ)):=by
    apply (estimate L N lnat pn).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left ln hc.le) (by linarith only [balance,up]) (by positivity) (by positivity)
  have exactPow: Z^(4*δ)*Z^δ=Z^(5*δ):=by rw [←Real.rpow_add zp];congr 1;ring
  calc B M N≤4*((C*(A^δ*Z^(4*δ)))*(2*(A*T*Z^δ))):=control.trans (mul_le_mul_of_nonneg_left est (by norm_num))
       _=(8*C*A^δ*A)*Z^(5*δ)*T:=by rw [←exactPow];ring
       _≤(8*C*A^δ*A)*Z^ε*((M:ℝ)+(N:ℝ)^γ):=mul_le_mul
         (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le z budget) (by positivity)) Tsum Tpos.le (by positivity)

end QuadraticLargeSieve.HeathBrownDyadic
