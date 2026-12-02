import QuadraticLargeSieve.PrimeHBLeadingEuler

/-! The two truncated signed arithmetic coefficients agree identically
through the cutoff. Their difference is confined to a finite high range. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading

def coef (k D T K w:ℕ) : ℤ := ∑e∈D.divisors,
  if e^k∣w ∧ w/e^k≤K ∧ Squarefree (w/e^k) ∧ (w/e^k).Coprime T then μ e else 0

def atN (w:ℕ):AF →+ ℤ :=
  {toFun:=fun f=>f w, map_zero':=rfl, map_add':=fun _ _=>rfl}

theorem evaluation (k:ℕ) (hk:0<k) {D:ℕ} (sf:Squarefree D) (T:ℕ) {w K:ℕ} (small:w≤K) :
    (euler k D*squarefreeAway T) w=coef k D T K w := by
  change atN w (_*_)=_
  rw [euler_divisors k hk sf,sum_mul,map_sum,coef]
  apply sum_congr rfl;intro e he
  rw [mul_assoc,←zsmul_eq_mul,map_zsmul]
  change (μ e) * ((spike (e^k)*squarefreeAway T) w)=_
  rw [dilate (pow_pos (Nat.pos_of_mem_divisors he) _)]
  have b:w/e^k≤K:=(Nat.div_le_self ..).trans small
  simp only [squarefreeAway,coe_mk,b,true_and]
  split_ifs <;> simp_all

def gap (D K w:ℕ):ℤ:=coef 1 D 1 K w-coef 2 D D K w

theorem cancel_below {D:ℕ} (sf:Squarefree D) {K w:ℕ} (h:w≤K) : gap D K w=0 := by
  rw [gap,←evaluation 1 (by decide) sf 1 h,←evaluation 2 (by decide) sf D h,low_euler sf,sub_self]

theorem term_exists {k D T K w:ℕ} (h:coef k D T K w≠0) :
    ∃e∈D.divisors, e^k∣w ∧ w/e^k≤K ∧ Squarefree (w/e^k) ∧ (w/e^k).Coprime T := by
  by_contra! no
  apply h;apply sum_eq_zero;intro e he
  exact if_neg (fun ⟨a,b,c,d⟩=>no e he a b c d)

theorem coef_upper {k D T K w:ℕ} (h:coef k D T K w≠0) : w≤D^k*K := by
  obtain ⟨e,he,div,lim,_,_⟩:=term_exists h
  rw [←Nat.mul_div_cancel' div]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2)
    (Nat.dvd_of_mem_divisors he)) _) lim

theorem high_support {D K w:ℕ} (sf:Squarefree D) (h:gap D K w≠0):
    K<w ∧ w≤D^2*K := by
  refine ⟨lt_of_not_ge (fun bad=>h (cancel_below sf bad)),?_⟩
  by_cases a:coef 1 D 1 K w=0
  · exact coef_upper (k:=2) (T:=D) (fun b=>h (by simp [gap,a,b]))
  · have lim:=coef_upper a
    simp only [pow_one] at lim
    exact lim.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) D))

theorem coef_bound (k D T K w:ℕ) : |coef k D T K w|≤(D.divisors.card:ℤ) := by
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑_∈D.divisors,(1:ℤ) := by
      apply sum_le_sum;intro e he;split_ifs
      · exact abs_moebius_le_one
      · simp
    _ = _ := by simp

theorem gap_bound (D K w:ℕ) : |gap D K w|≤2*(D.divisors.card:ℤ) :=
  (abs_sub _ _).trans (by linarith [coef_bound 1 D 1 K w,coef_bound 2 D D K w])

end QuadraticLargeSieve.HeathBrownDyadic.Leading
