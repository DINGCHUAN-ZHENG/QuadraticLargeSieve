import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

noncomputable section
open Finset Set
namespace QuadraticLargeSieve.AdditiveSieve

def residues (d:ℕ) := (Finset.range d).filter (fun u => u.Coprime d)

def nodes (D:Finset ℕ) : Finset (ℕ×ℕ) := D.biUnion fun d => (residues d).image fun u => (d,u)

def point (q:ℕ×ℕ) : ℝ := (q.2:ℝ) / q.1

theorem mem_nodes {D:Finset ℕ} {q:ℕ×ℕ} :
    q∈nodes D ↔ q.1∈D ∧ q.2<q.1 ∧ q.2.Coprime q.1 := by
  rcases q with ⟨d,u⟩
  simp [nodes,residues]

private theorem cross_ne {p q:ℕ×ℕ} (hp:p.2.Coprime p.1) (hq:q.2.Coprime q.1)
    (dp:0<p.1) (h:p≠q) : p.2*q.1≠q.2*p.1 := by
  intro eq
  have A : p.1 ∣ q.1 := hp.symm.dvd_of_dvd_mul_left (show p.1∣p.2*q.1 by rw [eq];exact dvd_mul_left ..)
  have B : q.1 ∣ p.1 := hq.symm.dvd_of_dvd_mul_left (show q.1∣q.2*p.1 by rw [←eq];exact dvd_mul_left ..)
  have den := Nat.dvd_antisymm A B
  rw [←den] at eq
  exact h (Prod.ext den (Nat.eq_of_mul_eq_mul_right dp eq))

theorem node_bounds {D:Finset ℕ} {q:ℕ×ℕ} (h:q∈nodes D) : 0≤point q ∧ point q≤1 := by
  have hu:=(mem_nodes.mp h).2.1
  unfold point
  exact ⟨by positivity, (div_le_one (by exact_mod_cast (Nat.zero_lt_of_lt hu))).mpr (by exact_mod_cast hu.le)⟩

theorem node_separation {D:Finset ℕ} {X:ℕ} (bound:∀d∈D,d≤X)
    (p:ℕ×ℕ) (hp:p∈nodes D) (q:ℕ×ℕ) (hq:q∈nodes D) (ne:p≠q) :
    1/(X:ℝ)^2 ≤ |point p-point q| := by
  obtain ⟨pD,pu,pc⟩:=mem_nodes.mp hp
  obtain ⟨qD,qu,qc⟩:=mem_nodes.mp hq
  have rp : (0:ℝ)<p.1 := by exact_mod_cast (Nat.zero_lt_of_lt pu)
  have rq : (0:ℝ)<q.1 := by exact_mod_cast (Nat.zero_lt_of_lt qu)
  have x : (0:ℝ)<X := rp.trans_le (by exact_mod_cast (bound _ pD))
  have gt : 1 ≤ |(p.2:ℝ)*q.1-(q.2:ℝ)*p.1| := by
    rcases lt_or_gt_of_ne (cross_ne pc qc (Nat.zero_lt_of_lt pu) ne) with l|l
    · have t : (p.2*q.1+1:ℕ)≤q.2*p.1 := l
      have t' : (p.2:ℝ)*q.1+1 ≤ (q.2:ℝ)*p.1 := by exact_mod_cast t
      exact le_abs.mpr (Or.inr (by linarith))
    · have t : (q.2*p.1+1:ℕ)≤p.2*q.1 := l
      have t' : (q.2:ℝ)*p.1+1 ≤ (p.2:ℝ)*q.1 := by exact_mod_cast t
      exact le_abs.mpr (Or.inl (by linarith))
  have den : (p.1:ℝ)*q.1 ≤ (X:ℝ)^2 := by
    rw [sq]; exact mul_le_mul (by exact_mod_cast (bound _ pD)) (by exact_mod_cast (bound _ qD)) rq.le x.le
  rw [point,point,div_sub_div _ _ rp.ne' rq.ne',abs_div,abs_of_pos (mul_pos rp rq)]
  exact div_le_div₀ (abs_nonneg _) (by simpa [mul_comm] using gt) (mul_pos rp rq) den

theorem nodes_sum (D:Finset ℕ) (f:ℕ×ℕ→ℝ) :
    (∑q∈nodes D,f q)=∑d∈D,∑u∈residues d,f (d,u) := by
  classical
  unfold nodes
  rw [Finset.sum_biUnion]
  · apply sum_congr rfl; intro d hd
    exact Finset.sum_image (fun _ _ _ _ h => Prod.mk.inj h |>.2)
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩:=mem_image.mp hx
    obtain ⟨b,_,e⟩:=mem_image.mp hy
    exact ne (Prod.mk.inj e).1.symm

end QuadraticLargeSieve.AdditiveSieve
