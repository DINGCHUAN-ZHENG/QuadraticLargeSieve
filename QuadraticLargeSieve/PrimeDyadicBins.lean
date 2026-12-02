import QuadraticLargeSieve.PrimeHeathBrownIteration
/-! Dyadic bins for the original cutoff of odd squarefree integers;
the isolated coefficient at 1 occupies a separate bin. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic
def bin (n:ℕ):ℕ:=if n≤1 then 0 else Nat.log 2 (n-1)+1
def count (X:ℕ):ℕ:=Nat.log 2 X+2
def piece (X j:ℕ):Finset ℕ:=(oddSquarefree X).filter (fun n=>bin n=j)

theorem metadata {n X:ℕ} (h:n∈oddSquarefree X): 1≤n ∧ n≤X ∧ Odd n ∧ Squarefree n:=by
  simpa only [oddSquarefree,mem_filter,mem_Icc,and_assoc] using h
theorem valid_bin {n X:ℕ} (h:n∈oddSquarefree X):bin n∈range (count X):=by
  have hx: n-1≤X:=by have q:=(metadata h).2.1;omega
  have l:=Nat.log_mono_right (b:=2) hx
  simp only [mem_range,bin,count];split <;> omega

theorem piece_zero {X:ℕ}:piece X 0⊆{1}:=by
  intro a ha
  obtain ⟨h,eq⟩:=mem_filter.mp ha
  have positive:=(metadata h).1
  rw [bin] at eq
  split at eq <;> simp_all <;> omega

theorem piece_block (X j:ℕ):piece X (j+1)⊆block (2^j):=by
  intro a ha
  obtain ⟨h,eq⟩:=mem_filter.mp ha
  obtain ⟨pos,bound,odd,sq⟩:=metadata h
  rw [bin] at eq
  split at eq
  · omega
  · rename_i gt
    have ne:a-1≠0:=by omega
    have lo:=Nat.pow_log_le_self 2 ne
    have hi:=Nat.lt_pow_succ_log_self (b:=2) (by decide) (a-1)
    have ex:Nat.log 2 (a-1)=j:=by omega
    rw [ex] at lo hi
    rw [pow_succ] at hi
    simp only [block,oddSquarefree,mem_filter,mem_Icc]
    exact ⟨⟨⟨pos,by omega⟩,odd,sq⟩,by omega⟩

theorem nonempty_scale {X j:ℕ} (h:(piece X (j+1)).Nonempty):2^j≤X:=by
  obtain ⟨n,hn⟩:=h
  have a:=(mem_filter.mp (piece_block _ _ hn)).2
  have b:=(metadata (mem_filter.mp hn).1).2.1
  omega

theorem piece_card (X j:ℕ): (piece X j).card≤X:=by
  have inc:piece X j⊆Icc 1 X:=by
    intro n h;have e:=metadata (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨e.1,e.2.1⟩
  simpa using card_le_card inc

theorem count_bound (δ:ℝ) (d:0<δ):∃D:ℝ,0<D ∧ ∀X:ℕ,0<X→(count X:ℝ)≤D*(X:ℝ)^δ:=by
  let a:ℝ:=(2:ℝ)^δ-1
  have apos:0<a:=sub_pos.mpr (Real.one_lt_rpow (by norm_num) d)
  refine ⟨2+1/a,by positivity,fun X hX=>?_⟩
  let n:=Nat.log 2 X
  have base:(2:ℝ)^n≤X:=by exact_mod_cast Nat.pow_log_le_self 2 hX.ne'
  have bound:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤2^n) base d.le
  have commute:((2:ℝ)^n)^δ=((2:ℝ)^δ)^n:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]
  have power:((2:ℝ)^δ)^n≤(X:ℝ)^δ:=commute ▸ bound
  have bern:=one_add_mul_le_pow (by linarith: -2≤a) n
  have eq:1+a=(2:ℝ)^δ:=by dsimp [a];ring
  rw [eq] at bern
  have low:1≤(X:ℝ)^δ:=Real.one_le_rpow (by exact_mod_cast hX) d.le
  have nn:(n:ℝ)≤(X:ℝ)^δ/a:=(le_div_iff₀ apos).mpr (by linarith)
  change ((Nat.log 2 X+2:ℕ):ℝ)≤_
  push_cast;change (n:ℝ)+2≤_
  calc
    _≤(X:ℝ)^δ/a+2*(X:ℝ)^δ:=by linarith
    _=_:=by ring
end QuadraticLargeSieve.HeathBrownDyadic
