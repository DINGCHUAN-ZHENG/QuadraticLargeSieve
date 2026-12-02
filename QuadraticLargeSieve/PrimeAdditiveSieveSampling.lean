import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Finset MeasureTheory Set
open scoped BigOperators Topology
namespace QuadraticLargeSieve.AdditiveSieve

private theorem sample_interval (F D G : ℝ → ℝ) (fc : Continuous F) (dc : Continuous D)
    (gc : Continuous G) (dn : ∀ x, -D x ≤ G x) (gn : ∀x,0 ≤ G x)
    (der : ∀x, HasDerivAt F (D x) x) (t δ : ℝ) (pos : 0 < δ) :
    δ * F t ≤ (∫x in t..t+δ,F x) + δ * (∫x in t..t+δ,G x) := by
  have leq : t ≤ t+δ := by linarith
  have point (x:ℝ) (hx:x ∈ Icc t (t+δ)) : F t ≤ F x + (∫y in t..t+δ,G y) := by
    have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=x) (fun y _ => der y) (dc.intervalIntegrable ..)
    have b:=intervalIntegral.integral_mono hx.1 (dc.neg.intervalIntegrable (μ:=volume) ..)
      (gc.intervalIntegrable ..) dn
    have m:=intervalIntegral.integral_mono_interval (le_refl t) hx.1 hx.2 (Filter.Eventually.of_forall gn) (gc.intervalIntegrable (μ:=volume) ..)
    change (∫ u in t..x, -D u) ≤ _ at b
    rw [intervalIntegral.integral_neg,e] at b
    linarith
  have h:=intervalIntegral.integral_mono_on leq
    (intervalIntegrable_const (μ:=volume) (c:=F t))
    ((fc.add continuous_const).intervalIntegrable ..) point
  change _ ≤ (∫ u in t..t+δ, F u + (∫ y in t..t+δ, G y)) at h
  rw [intervalIntegral.integral_add (fc.intervalIntegrable ..) (intervalIntegrable_const ..)] at h
  simpa [intervalIntegral.integral_const,smul_eq_mul] using h

private theorem sum_intervals {ι : Type*} (s : Finset ι) (p : ι → ℝ) {δ:ℝ} (hd:0<δ) (h1:δ≤1)
    (p0 : ∀i∈s,0≤p i) (p1 : ∀i∈s,p i≤1)
    (gap : ∀i∈s,∀j∈s,i≠j → δ≤|p i-p j|)
    (f:ℝ→ℝ) (nn:∀x,0≤f x) (cont:Continuous f) :
    (∑i∈s, ∫x in p i..p i+δ, f x) ≤ ∫x in (0:ℝ)..2, f x := by
  classical
  let J (i:ι) := Ioc (p i) (p i+δ)
  have hi(i:ι):p i ≤ p i + δ := by linarith
  have dis : Set.Pairwise (s:Set ι) (Function.onFun Disjoint J) := by
    intro i hI j hJ ne
    apply Set.disjoint_left.mpr; intro x hx hy
    have h:=gap i hI j hJ ne
    have hp:=hx.1;have hq:=hx.2;have hr:=hy.1;have ht:=hy.2
    rcases le_abs.mp h with H|H <;> linarith
  have sub:(⋃i∈s,J i) ⊆ Ioc (0:ℝ) 2 := by
    intro x hx;obtain ⟨i,hi,hx⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(p0 i hi).trans_lt hx.1,hx.2.trans (by linarith [p1 i hi])⟩
  simp_rw [intervalIntegral.integral_of_le (hi _)]
  rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤2)]
  change (∑i∈s,∫x in J i,f x) ≤ _
  rw [←MeasureTheory.integral_biUnion_finset s (fun _ _=>measurableSet_Ioc) dis
    (fun i _=>(cont.intervalIntegrable (μ:=volume) (p i) (p i+δ)).1)]
  exact setIntegral_mono_set ((cont.intervalIntegrable (μ:=volume) 0 2).1)
    (Filter.Eventually.of_forall nn) (Filter.Eventually.of_forall sub)

theorem separated_sampling {ι : Type*} (s:Finset ι) (p:ι→ℝ) (δ:ℝ) (hd:0<δ) (h1:δ≤1)
    (p0:∀i∈s,0≤p i) (p1:∀i∈s,p i≤1) (gap:∀i∈s,∀j∈s,i≠j→δ≤|p i-p j|)
    (F D G:ℝ→ℝ) (fc:Continuous F) (dc:Continuous D) (gc:Continuous G)
    (fn:∀x,0≤F x) (gn:∀x,0≤G x) (dn:∀x,-D x ≤ G x) (der:∀x,HasDerivAt F (D x) x) :
    δ*(∑i∈s,F (p i)) ≤ (∫x in (0:ℝ)..2,F x) + δ*(∫x in (0:ℝ)..2,G x) := by
  calc _ = ∑i∈s,δ*F (p i) := Finset.mul_sum ..
       _ ≤ ∑i∈s,((∫x in p i..p i+δ,F x) + δ*(∫x in p i..p i+δ,G x)) :=
         sum_le_sum (fun i _=>sample_interval F D G fc dc gc dn gn der (p i) δ hd)
       _ = _ := by rw [sum_add_distrib,←mul_sum]
       _ ≤ _ := add_le_add (sum_intervals s p hd h1 p0 p1 gap F fn fc)
         (mul_le_mul_of_nonneg_left (sum_intervals s p hd h1 p0 p1 gap G gn gc) hd.le)

end QuadraticLargeSieve.AdditiveSieve
