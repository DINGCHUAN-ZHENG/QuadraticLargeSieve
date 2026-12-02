import QuadraticLargeSieve.PrimeHBLargeGCDMobius

/-! Exact Euler factors of the two main terms in Heath-Brown's Lemma 5.
Dirichlet multiplication by a point mass is dilation of the argument. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading

abbrev AF := ArithmeticFunction ℤ

/-- Dirichlet point mass, with the zero index giving the zero function. -/
def spike (n:ℕ) : AF := ⟨fun w=>if w=n ∧ 0<n then 1 else 0,by split_ifs with h; omega; rfl⟩

theorem spike_apply (n w:ℕ) : spike n w=if w=n ∧ 0<n then 1 else 0 := rfl

theorem spike_one : spike 1=1 := by ext w;simp [spike_apply,ArithmeticFunction.one_apply]

theorem dilate {e:ℕ} (ep:0<e) (f:AF) (w:ℕ) :
    (spike e*f) w=if e∣w then f (w/e) else 0 := by
  by_cases wz:w=0
  · simp [wz]
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j=>spike e i*f j)]
  simp only [spike_apply,ep,and_true,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Nat.mem_divisors,wz,ne_eq,not_false_eq_true,and_true]

theorem spike_mul {e b:ℕ} (ep:0<e) (bp:0<b) : spike e*spike b=spike (e*b) := by
  ext w
  rw [dilate ep,spike_apply,spike_apply]
  by_cases h:e∣w
  · obtain ⟨t,rfl⟩:=h
    simp [ep,bp,Nat.mul_pos ep bp,Nat.mul_div_cancel_left,_root_.mul_right_inj' ep.ne']
  · have hn:w≠e*b:=fun eq=>h (eq ▸ dvd_mul_right ..)
    simp [h,hn]

/-- The completely multiplicative assignment e ↦ the point mass at e^k. -/
def spikePower (k:ℕ) (hk:0<k) : ArithmeticFunction AF :=
  ⟨fun e=>spike (e^k),by ext w;simp [Nat.zero_pow hk,spike_apply]⟩

theorem spikePower_mult (k:ℕ) (hk:0<k) : IsMultiplicative (spikePower k hk) := by
  rw [IsMultiplicative.iff_ne_zero]
  constructor
  · change spike (1^k)=1;simp [spike_one]
  · intro a b ha hb _
    change spike ((a*b)^k)=spike (a^k)*spike (b^k)
    rw [spike_mul (pow_pos (Nat.pos_of_ne_zero ha) _) (pow_pos (Nat.pos_of_ne_zero hb) _),mul_pow]

def euler (k:ℕ) (D:ℕ) : AF := ∏p∈D.primeFactors,(1-spike (p^k))

theorem euler_divisors (k:ℕ) (hk:0<k) {D:ℕ} (sf:Squarefree D):
    euler k D=∑e∈D.divisors,(μ e : AF)*spike (e^k) :=
  IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree (spikePower k hk) (spikePower_mult k hk) sf

def squarefreeAway (T:ℕ) : AF :=
  ⟨fun w=>if Squarefree w ∧ w.Coprime T then 1 else 0,by simp⟩

theorem squarefree_split {p T:ℕ} (pr:p.Prime) (pt:p.Coprime T) :
    squarefreeAway T=squarefreeAway (p*T)+spike p*squarefreeAway (p*T) := by
  ext w
  rw [ArithmeticFunction.add_apply,dilate pr.pos]
  by_cases dvd:p∣w
  · obtain ⟨b,rfl⟩:=dvd
    have npc:¬(p*b).Coprime p:=fun h=>pr.not_dvd_one (h ▸ Nat.dvd_gcd (dvd_mul_right ..) (dvd_refl _))
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ pr.pos,squarefreeAway,ArithmeticFunction.coe_mk,
      Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,npc,false_and,if_false,zero_add,
      pt,true_and,Nat.squarefree_mul_iff,pr.squarefree,true_and]
    have comm:p.Coprime b ↔ b.Coprime p:=Nat.coprime_comm
    split_ifs <;> first | rfl | tauto
  · have cp:w.Coprime p := (pr.coprime_iff_not_dvd.mpr dvd).symm
    simp only [if_neg dvd,add_zero,squarefreeAway,ArithmeticFunction.coe_mk,Nat.coprime_mul_iff_right,cp,true_and]
    split_ifs <;> first | rfl | tauto

theorem squarefree_prime_transfer {p T:ℕ} (pr:p.Prime) (pt:p.Coprime T) :
    (1-spike p)*squarefreeAway T=(1-spike (p^2))*squarefreeAway (p*T) := by
  rw [squarefree_split pr pt, sq,←spike_mul pr.pos pr.pos];ring

theorem transfer_finset (s:Finset ℕ) (T:ℕ) (pr:∀p∈s,Nat.Prime p) (cp:∀p∈s,p.Coprime T) :
    (∏p∈s,(1-spike p))*squarefreeAway T=
    (∏p∈s,(1-spike (p^2)))*squarefreeAway ((∏p∈s,p)*T) := by
  induction s using Finset.induction_on generalizing T with
  | empty => simp
  | @insert p s hp ih =>
    have pp:=pr p (mem_insert_self ..)
    have pc:=cp p (mem_insert_self ..)
    have pr' (q) (hq:q∈s):=pr q (mem_insert_of_mem hq)
    have cp' (q) (hq:q∈s): q.Coprime (p*T):=Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_primes (pr' q hq) pp).2 (by rintro rfl;exact hp hq),cp q (mem_insert_of_mem hq)⟩
    simp only [prod_insert hp]
    rw [mul_right_comm p _ T, mul_comm (p*T)]
    calc
      _=(∏q∈s,(1-spike q))*((1-spike p)*squarefreeAway T):=by ring
      _=(1-spike (p^2))*((∏q∈s,(1-spike q))*squarefreeAway (p*T)):=by rw [squarefree_prime_transfer pp pc];ring
      _=_:=by rw [ih _ pr' cp'];ring

theorem low_euler {D:ℕ} (sf:Squarefree D) :
    euler 1 D*squarefreeAway 1=euler 2 D*squarefreeAway D := by
  simpa [euler,Nat.prod_primeFactors_of_squarefree sf] using
    transfer_finset D.primeFactors 1 (fun _=>Nat.prime_of_mem_primeFactors) (fun _ _=>Nat.coprime_one_right _)

end QuadraticLargeSieve.HeathBrownDyadic.Leading
