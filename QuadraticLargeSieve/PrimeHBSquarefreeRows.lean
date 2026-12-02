import QuadraticLargeSieve.PrimeHBKernelDivisors
import QuadraticLargeSieve.PrimeHBGaussianGram

/-! All positive squarefree rows of the two completed sums reduce to actual
odd-squarefree rows of multiplier 1 or 2 (including the row 1). -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic
namespace Physical

def cores (K:ℕ):Finset ℕ:=(Icc 1 K).filter Squarefree
theorem mem_cores {b K:ℕ}:b∈cores K↔b≤K ∧ Squarefree b:=by
  simp only [cores,mem_filter,mem_Icc];exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨Nat.pos_of_ne_zero h.2.ne_zero,h.1⟩,h.2⟩⟩

theorem core_subtype_sum {R:Type*} [AddCommMonoid R] (K:ℕ) (f:ℕ→R):
    ∑b∈smallCores K,f b.val=∑b∈cores K,f b:=by
  classical
  apply sum_nbij' Subtype.val (fun b=>if h:Squarefree b then ⟨b,h⟩ else ⟨1,squarefree_one⟩)
  · intro b hb;exact mem_cores.mpr ⟨mem_small.mp hb,b.2⟩
  · intro b hb;obtain ⟨u,s⟩:=mem_cores.mp hb;simp only [dif_pos s,Finset.mem_coe,mem_small,u]
  · intro b _;apply Subtype.ext;simp only [dif_pos b.2]
  · intro b hb;obtain ⟨_,s⟩:=mem_cores.mp hb;simp [s]
  · intro _ _;rfl

theorem all_squarefree_rows {R:Type*} [AddCommMonoid R] (K:ℕ) (f:ℕ→R):
    ∑b∈cores K,f b=(∑b∈oddSquarefree K,f b)+∑b∈oddSquarefree (K/2),f (2*b):=by
  classical
  have odd:(cores K).filter Odd=oddSquarefree K:=by
    ext b;simp only [cores,oddSquarefree,mem_filter,mem_Icc];tauto
  rw [←sum_filter_add_sum_filter_not (cores K) Odd,odd]
  congr 1
  refine sum_bij' (fun b _=>b/2) (fun k _=>2*k) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,no⟩:=mem_filter.mp hb
    obtain ⟨up,sq⟩:=mem_cores.mp hb
    have dv:2∣b:=even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no)
    have back:=Nat.mul_div_cancel' dv
    have s:Squarefree (2*(b/2)):=by rw [back];exact sq
    have o:Odd (b/2):=Nat.not_even_iff_odd.mp (fun e=>Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul s) (even_iff_two_dvd.mp e))
    simp only [oddSquarefree,mem_filter,mem_Icc];exact ⟨⟨Nat.pos_of_ne_zero s.of_mul_right.ne_zero,Nat.div_le_div_right up⟩,o,s.of_mul_right⟩
  · intro k hk;obtain ⟨h,o,s⟩:=mem_filter.mp hk
    have co:Nat.Coprime 2 k:=Nat.prime_two.coprime_iff_not_dvd.mpr (fun d=>(Nat.not_even_iff_odd.mpr o) (even_iff_two_dvd.mpr d))
    exact mem_filter.mpr ⟨mem_cores.mpr ⟨(Nat.mul_le_mul_left 2 (mem_Icc.mp h).2).trans (Nat.mul_div_le ..),
      (Nat.squarefree_mul co).mpr ⟨Nat.prime_two.squarefree,s⟩⟩,Nat.not_odd_iff_even.mpr (even_two_mul k)⟩
  · intro b hb;exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mem_filter.mp hb).2))
  · intro k _;exact Nat.mul_div_cancel_left _ (by decide)
  · intro b hb;rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mem_filter.mp hb).2))]

def twistColumn (s:ℕ) (a:ℕ→ℂ) (i:ℕ):ℂ:=a i*symbol s i

theorem symbol_dilation {i j:ℕ} (ip:i≠0) (jp:j≠0) (s b:ℕ):
    symbol (s*b) (i*j)=symbol s i*symbol s j*symbol b (i*j):=by
  unfold symbol;simp only [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_right' _ ip jp,Int.cast_mul];ring

theorem dilated_weightedRow (P Q J K:Finset ℕ) (a c:ℕ→ℂ) (d s b:ℕ)
    (ip:∀i∈P,i≠0) (jp:∀j∈Q,j≠0) (F:ℝ→ℂ) (r u v:ℝ):
    Separate.weightedRow P Q J K a c d (s*b) F r u v=
      Separate.weightedRow P Q J K (twistColumn s a) (twistColumn s c) d b F r u v:=by
  unfold Separate.weightedRow;apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  by_cases h:Separate.admissible d J K i j
  · simp only [if_pos h,symbol_dilation (ip i hi) (jp j hj),twistColumn];ring
  · simp [h]

end Physical
end QuadraticLargeSieve.HeathBrownDyadic
