import QuadraticLargeSieve.PrimeHBLargeGCDExpansion
import QuadraticLargeSieve.PrimeHBLargeGCDDivisors

/-! Heath-Brown, Lemma 2, with the actual Gaussian weight and all positive
rows retained. The selected smaller column scale is independent of the
coefficient vector and the divisor-loss constant depends only on ε. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic.Wide

private theorem multiplicity (T S:Finset ℕ) (a:ℕ→ℂ) (zero:∀n∈S,n≠0) :
    (∑e∈T,τ e*normSq (multiples S e) a)≤∑n∈S,τ n^2*‖a n‖^2 := by
  simp only [normSq,multiples,sum_filter,mul_sum]
  rw [sum_comm];apply sum_le_sum;intro n hn
  calc _ = (∑e∈T with e∣n,τ e)*‖a n‖^2 := by
             rw [sum_mul,sum_filter];apply sum_congr rfl;intro e he;split_ifs <;> simp
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
         have sub:{e∈T|e∣n}⊆n.divisors:=fun e he=>Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,zero n hn⟩
         calc _≤∑_e∈n.divisors,τ n:=by
                 apply (sum_le_sum (fun e (he:e∈Finset.filter (fun e=>e∣n) T)=>τ_mono (zero n hn) (mem_filter.mp he).2)).trans
                 exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.cast_nonneg _)
              _=_:=by simp [τ,pow_two]

theorem zero_gcd {N:ℝ} (nn:0≤N) (M:ℝ) (K:ℕ) (a:ℕ→ℂ) : pairForm M K (columns N) 0 a=0 := by
  have no (i:ℕ) (hi:i∈columns N) (j:ℕ) : Nat.gcd i j≠0:=Nat.gcd_ne_zero_left ((mem_columns nn).mp hi).2.2.ne_zero
  have Z (m:Positive) : (∑i∈columns N,∑j∈columns N,if Nat.gcd i j=0 then pairTerm i j a m else 0)=0 := by
    apply sum_eq_zero;intro i hi;apply sum_eq_zero;intro j _
    exact if_neg (no i hi j)
  unfold pairForm;simp only [Z,mul_zero,tsum_zero]

private theorem small_bound {M N:ℝ} (pos:0<M) (nn:0≤N) (K D:ℕ) (a:ℕ→ℂ) :
    (∑d∈range (D+1),pairForm M K (columns N) d a)≤(∑d∈Icc 1 D,C M N K d)*normSq (columns N) a := by
  have core:(Icc 1 D:Finset ℕ)⊆range (D+1):=fun i hi=>mem_range.mpr (by have := (mem_Icc.mp hi).2;omega)
  rw [←sum_subset (f:=fun d=>pairForm M K (columns N) d a) core (by
    intro i hi no;have up:=mem_range.mp hi
    have e:i=0:=by by_contra nz;apply no;exact mem_Icc.mpr ⟨by omega,by omega⟩
    subst i;exact zero_gcd nn M K a),sum_mul]
  exact sum_le_sum (fun d _=>control_C _ pos K d a)

theorem choose_scale {M N:ℝ} (nn:0≤N) (K D U:ℕ) (dp:0<D) :
    ∃ y:ℝ,0≤y ∧ y≤N/D ∧ ∀e∈range (U+1),D<e→B M (N/e) K≤B M y K := by
  let T:=insert (D+1) ((range (U+1)).filter (D<·))
  obtain ⟨j,hj,maxJ⟩:=T.exists_max_image (fun e:ℕ=>B M (N/e) K) ⟨D+1,mem_insert_self ..⟩
  have dj:D<j:=by rcases mem_insert.mp hj with h|h;omega;exact (mem_filter.mp h).2
  refine ⟨N/j,div_nonneg nn (Nat.cast_nonneg j),div_le_div_of_nonneg_left nn (by exact_mod_cast dp) (by exact_mod_cast dj.le),?_⟩
  intro e he de;exact maxJ e (mem_insert_of_mem (mem_filter.mpr ⟨he,de⟩))

theorem raw_descent {M N:ℝ} (pos:0<M) (nn:0≤N) (K D:ℕ) {y:ℝ}
    (major:∀e∈range (⌊2*N⌋₊+1),D<e→B M (N/e) K≤B M y K) (a:ℕ→ℂ):
    rowForm M K (columns N) a ≤ (∑d∈range (D+1),pairForm M K (columns N) d a)+
      B M y K*∑n∈columns N,τ n^2*‖a n‖^2 := by
  rw [gaussian_expansion pos nn K D]
  apply add_le_add_right
  let T:=range (⌊2*N⌋₊+1)
  let S:=columns N
  have bn:=B_nonnegative y pos K
  calc _≤∑e∈T,B M y K*(τ e*normSq (multiples S e) a):=by
         apply sum_le_sum;intro e he
         have en:0≤normSq (multiples S e) a:=sum_nonneg (fun _ _=>sq_nonneg _)
         have te:0≤τ e:=Nat.cast_nonneg _
         by_cases de:D<e
         · have p:0<e:=by omega
           have le:= (le_abs_self (mobiusCut D e:ℝ)).trans (mobiusCut_abs D e)
           have rn:0≤rowForm M K (multiples S e) a:=tsum_nonneg (fun m=>mul_nonneg (weight_nonneg ..) (sq_nonneg _))
           calc _≤τ e*rowForm M K (multiples S e) a:=mul_le_mul_of_nonneg_right le rn
                _≤τ e*(B M y K*normSq (multiples S e) a):=mul_le_mul_of_nonneg_left
                   ((cofactor_bound pos nn K p a).trans (mul_le_mul_of_nonneg_right (major e he de) en)) te
                _=_:=by ring
         · rw [mobiusCut_small (le_of_not_gt de)];simp only [Int.cast_zero,zero_mul]
           exact mul_nonneg bn (mul_nonneg te en)
       _ ≤ _:= by
         rw [←mul_sum];exact mul_le_mul_of_nonneg_left
           (multiplicity T S a (fun n hn=>((mem_columns nn).mp hn).2.2.ne_zero)) bn

private theorem row_descent {M N:ℝ} (pos:0<M) (nn:0≤N) (K D:ℕ) {y:ℝ}
    (major:∀e∈range (⌊2*N⌋₊+1),D<e→B M (N/e) K≤B M y K) (a:ℕ→ℂ):
    rowForm M K (columns N) a ≤ (∑d∈Icc 1 D,C M N K d)*normSq (columns N) a+
      B M y K*∑n∈columns N,τ n^2*‖a n‖^2 := by
  exact (raw_descent pos nn K D major a).trans (add_le_add_left (small_bound pos nn K D a) _)

/-- The ε-loss, large-gcd truncation and strict width descent of original
Lemma 2, for the real Gaussian form with all positive row indices. -/
theorem lemma_two {ε:ℝ} (ep:0<ε) : ∃A:ℝ,1≤A ∧ ∀(M N:ℝ) (K D:ℕ),0<M→0≤N→0<D→
    ∃y:ℝ,0≤y ∧ y≤N/D ∧ B M N K≤A*N^ε*B M y K + ∑d∈Icc 1 D,C M N K d := by
  obtain ⟨A,pA,τbound⟩:=divisor_power ep
  let H:=max 1 (A*2^ε)
  refine ⟨H,le_max_left ..,?_⟩
  intro M N K D pm nn dp
  obtain ⟨y,yn,yl,major⟩:=choose_scale (M:=M) nn K D ⌊2*N⌋₊ dp
  refine ⟨y,yn,yl,?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  change rowForm M K (columns N) a / normSq (columns N) a ≤ _
  have conn:=row_descent pm nn K D major a
  have bn:=B_nonnegative y pm K
  have cn:0≤∑d∈Icc 1 D,C M N K d:=sum_nonneg (fun d _=>C_nonnegative N pm K d)
  have hu:0≤H:=le_trans zero_le_one (le_max_left ..)
  have loss: (∑n∈columns N,τ n^2*‖a n‖^2)≤(H*N^ε)*normSq (columns N) a := by
    rw [normSq,mul_sum];apply sum_le_sum;intro n hn
    obtain ⟨bounds,_,sf⟩:=(mem_columns nn).mp hn
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc _≤A*(n:ℝ)^ε:=τbound n sf
         _≤A*(2*N)^ε:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) bounds.2 ep.le) pA.le
         _≤_:=by rw [Real.mul_rpow (by norm_num) nn,←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg nn _)
  rcases (sum_nonneg (s:=columns N) (fun i _=>sq_nonneg ‖a i‖)).eq_or_lt with z|p
  · change 0=normSq _ _ at z
    rw [←z,div_zero];exact add_nonneg (mul_nonneg (mul_nonneg hu (Real.rpow_nonneg nn _)) bn) cn
  · change 0<normSq (columns N) a at p
    apply (div_le_iff₀ p).mpr
    exact conn.trans ((add_le_add_right (mul_le_mul_of_nonneg_left loss bn) _).trans_eq (by ring))

end QuadraticLargeSieve.HeathBrownDyadic.Wide
