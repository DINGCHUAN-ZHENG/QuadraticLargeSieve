import QuadraticLargeSieve.PrimeHBWeightedGram
import QuadraticLargeSieve.SquarefreeCofactors

/-! Divisor separation in Heath-Brown's Lemma 10. The two independently
filtered denominator sets retain their original gcd with the prescribed
divisor. This also makes every subsequently introduced common divisor
coprime to the two separated divisors on nonempty pieces. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate

def factors (d:ℕ):Finset (ℕ×ℕ):=d.divisorsAntidiagonal.filter (fun u=>u.1.Coprime u.2)
def strip (P:Finset ℕ) (d u h:ℕ):Finset ℕ:=P.filter (fun n=>d.gcd n=u ∧ h∣n)

theorem coprime_test {n H:ℕ} (nz:n≠0) (cap:n≤H) (j:ℕ):
    (∑h∈range (H+1),if h∣n ∧ h∣j then (μ h:ℂ) else 0)=(if n.Coprime j then 1 else 0):=by
  classical
  have sub:n.divisors⊆range (H+1):=fun h hh=>mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.dvd_of_mem_divisors hh)).trans cap))
  have ex:(range (H+1)).filter (fun h=>h∣n)=n.divisors:=by
    ext h;simp only [mem_filter,mem_range,Nat.mem_divisors,nz,ne_eq,not_false_eq_true,and_true]
    exact ⟨And.right,fun dvd=>⟨mem_range.mp (sub (Nat.mem_divisors.mpr ⟨dvd,nz⟩)),dvd⟩⟩
  simp only [ite_and,←sum_filter,ex]
  have e:=divisor_coprime_test nz j
  simp only [←sum_filter] at e
  by_cases hc:n.Coprime j
  · simp only [if_pos hc.symm] at e;simp only [if_pos hc];exact_mod_cast e
  · have h':¬j.Coprime n:=fun h=>hc h.symm
    simp only [if_neg h'] at e;simp only [if_neg hc];exact_mod_cast e

private theorem factors_test {d n m:ℕ} (hd:d≠0) (co:n.Coprime m):
    (d.gcd n,d.gcd m)∈factors d ↔ d∣n*m:=by
  have gp:(d.gcd n).Coprime (d.gcd m):=Nat.Coprime.of_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..) co
  simp only [factors,mem_filter,Nat.mem_divisorsAntidiagonal,hd,ne_eq,not_false_eq_true,and_true,gp]
  exact ⟨fun h=>(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime co).mp h.1,fun h=>⟨(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime co).mpr h,gp⟩⟩

/-- Exact finite expansion, before taking absolute values; the two
denominator masks are independent for every outer pair of divisors. -/
theorem restricted_expansion {d H:ℕ} (hd:d≠0) (P Q:Finset ℕ)
    (non:∀n∈P,n≠0) (len:∀n∈P,n≤H) (f:ℕ→ℕ→ℂ):
    (∑n∈P,∑m∈Q,(if n.Coprime m ∧ d∣n*m then f n m else 0))=
    ∑u∈factors d,∑h∈range (H+1),(μ h:ℂ)*(∑n∈strip P d u.1 h,∑m∈strip Q d u.2 h,f n m):=by
  classical
  have point (n:ℕ) (hn:n∈P) (m:ℕ):(if n.Coprime m ∧ d∣n*m then f n m else 0)=
      ∑u∈factors d,∑h∈range (H+1),if (d.gcd n=u.1 ∧ h∣n) ∧ (d.gcd m=u.2 ∧ h∣m) then
        (μ h:ℂ)*f n m else 0:=by
    let pair:ℕ×ℕ:=(d.gcd n,d.gcd m)
    have inside (u:ℕ×ℕ) (h:ℕ):
        (if (d.gcd n=u.1 ∧ h∣n) ∧ (d.gcd m=u.2 ∧ h∣m) then (μ h:ℂ)*f n m else 0)=
        (if u=pair then (if h∣n ∧ h∣m then (μ h:ℂ) else 0)*f n m else 0):=by
      rcases u with ⟨i,j⟩
      by_cases a:d.gcd n=i <;> by_cases b:d.gcd m=j <;> simp [pair,Prod.ext_iff,eq_comm (a:=i),eq_comm (a:=j),a,b,ite_mul]
    simp_rw [inside,←ite_sum_zero,←sum_mul]
    rw [coprime_test (non n hn) (len n hn) m,sum_ite_eq']
    by_cases co:n.Coprime m
    · by_cases dd:d∣n*m <;> simp_all [pair,factors_test hd co]
    · simp [co]
  have term (u:ℕ×ℕ) (h:ℕ):(μ h:ℂ)*(∑n∈strip P d u.1 h,∑m∈strip Q d u.2 h,f n m)=
      ∑n∈P,∑m∈Q,if (d.gcd n=u.1 ∧ h∣n) ∧ (d.gcd m=u.2 ∧ h∣m) then (μ h:ℂ)*f n m else 0:=by
    simp only [strip,sum_filter,mul_sum];apply sum_congr rfl;intro n _
    by_cases z:d.gcd n=u.1 ∧ h∣n <;> simp [z,mul_sum,mul_ite]
  simp_rw [term]
  simp_rw [sum_comm (s:=range (H+1)) (t:=P)]
  rw [sum_comm (s:=factors d) (t:=P)]
  apply sum_congr rfl;intro n hn
  simp_rw [sum_comm (s:=range (H+1)) (t:=Q)]
  rw [sum_comm (s:=factors d) (t:=Q)]
  apply sum_congr rfl;intro m _
  rw [point n hn m]

end QuadraticLargeSieve.HeathBrownDyadic.Separate
