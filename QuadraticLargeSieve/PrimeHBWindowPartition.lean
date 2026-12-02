import QuadraticLargeSieve.PrimeHBGaussianWindowErrors

/-! Exact finite separation of the squarefree row and both projections
of the divisor of a coprime product. End windows are retained. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate
namespace Partition

def floorScale : ℕ→ℕ | 0=>1 | j+1=>2^j
def bucket (H t:ℕ):Finset ℕ:=(Icc 1 H).filter (fun x=>bin x=t)
def rowBin (S:Finset ℕ) (j:ℕ):Finset ℕ:=S.filter (fun b=>bin b=j)

theorem scale_positive (j:ℕ):0<floorScale j:=by cases j <;> simp [floorScale]
theorem bin_range {n H:ℕ} (h:n≤H):bin n∈range (count H):=by
  have le: n-1≤H:=by omega
  have l:=Nat.log_mono_right (b:=2) le
  simp only [mem_range,bin,count];split <;> omega

theorem bucket_interval {x H j:ℕ} (h:x∈bucket H j):
    floorScale j≤x ∧ x≤2*floorScale j:=by
  obtain ⟨mem,eq⟩:=mem_filter.mp h
  obtain ⟨pos,_⟩:=mem_Icc.mp mem
  unfold bin at eq
  split at eq
  · subst j;simp only [floorScale];omega
  · rename_i gt
    subst j
    have lo:=Nat.pow_log_le_self 2 (show x-1≠0 by omega)
    have hi:=Nat.lt_pow_succ_log_self (b:=2) (by decide) (x-1)
    simp only [floorScale,pow_succ] at *;omega

theorem bucket_card {H j:ℕ}:(bucket H j).card≤floorScale j:=by
  cases j with
  | zero =>
    have h:bucket H 0 ⊆ {1}:=by
      intro x hx
      obtain ⟨mem,eq⟩:=mem_filter.mp hx
      have p:=(mem_Icc.mp mem).1
      unfold bin at eq;split at eq <;> simp_all <;> omega
    simpa [floorScale] using card_le_card h
  | succ j =>
    have h:bucket H (j+1)⊆Ioc (2^j) (2*2^j):=by
      intro x hx
      have hi:=(bucket_interval hx).2
      have eq:=(mem_filter.mp hx).2
      unfold bin at eq;split at eq
      · omega
      · rename_i gt
        have low:=Nat.pow_log_le_self 2 (show x-1≠0 by omega)
        have idx:Nat.log 2 (x-1)=j:=by omega
        rw [idx] at low
        exact mem_Ioc.mpr ⟨by omega,hi⟩
    simpa only [Nat.card_Ioc,show 2*2^j-2^j=2^j by omega,floorScale] using card_le_card h

theorem rows_covered {S:Finset ℕ} {B:ℕ} (h:S⊆oddSquarefree B) (j:ℕ):
    RowWindow (rowBin S j) (floorScale j):=by
  have inc:rowBin S j ⊆piece B j:=fun _ hz=>mem_filter.mpr ⟨h (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  cases j with
  | zero=>exact Or.inr ⟨rfl,inc.trans piece_zero⟩
  | succ j=>exact Or.inl (inc.trans (piece_block B j))

structure Data where
  B:ℕ
  N:ℕ
  L:ℕ
  S:Finset ℕ
  P:Finset ℕ
  Q:Finset ℕ
  D:Finset ℕ
  rows:S⊆oddSquarefree B
  left:P⊆block N
  right:Q⊆block L
  dp:∀d∈D,d≠0
  np:0<N
  lp:0<L

def Data.window (s:Data) (i j k:ℕ):Windows where
  M:=floorScale i
  N:=s.N
  L:=s.L
  lo:=floorScale j
  hi:=floorScale k
  rows:=rowBin s.S i
  left:=s.P
  right:=s.Q
  divisors:=s.D
  fst:=bucket (2*s.N) j
  snd:=bucket (2*s.L) k
  rows_in:=rows_covered s.rows i
  left_in:=s.left
  right_in:=s.right
  row_pos:=scale_positive i
  left_pos:=s.np
  right_pos:=s.lp
  divisor_pos:=s.dp
  lo_pos:=scale_positive j
  hi_pos:=scale_positive k
  fst_low:=fun _ h=>(bucket_interval h).1
  snd_low:=fun _ h=>(bucket_interval h).1

def Data.raw (s:Data) (a c:ℕ→ℂ) (d b:ℕ) (F:ℝ→ℂ) (r u v:ℝ):ℂ:=
  ∑n∈s.P,∑m∈s.Q,if n.Coprime m ∧ d∣n*m then
    a n*c m*symbol b (n*m)*F (r+u*Real.log n+v*Real.log m) else 0

theorem transpose_four {R:Type*} [AddCommMonoid R] (I J P Q:Finset ℕ) (f:ℕ→ℕ→ℕ→ℕ→R):
    (∑i∈I,∑j∈J,∑n∈P,∑m∈Q,f i j n m)=∑n∈P,∑m∈Q,∑i∈I,∑j∈J,f i j n m:=by
  have s:=sum_comm (s:=I×ˢJ) (t:=P×ˢQ) (f:=fun ij nm=>f ij.1 ij.2 nm.1 nm.2)
  simpa only [sum_product] using s

theorem Data.split_row (s:Data) (a c:ℕ→ℂ) (d b i:ℕ) (F:ℝ→ℂ) (r u v:ℝ):
    s.raw a c d b F r u v=
    ∑j∈range (count (2*s.N)),∑k∈range (count (2*s.L)),(s.window i j k).row a c d b F r u v:=by
  unfold raw Windows.row weightedRow
  simp only [window]
  rw [transpose_four (range (count (2*s.N))) (range (count (2*s.L))) s.P s.Q]
  apply sum_congr rfl;intro n hn
  apply sum_congr rfl;intro m hm
  obtain ⟨ng,ng',_,_⟩:=block_mem_exact.mp (s.left hn)
  obtain ⟨mg,mg',_,_⟩:=block_mem_exact.mp (s.right hm)
  have gn:0<d.gcd n:=Nat.gcd_pos_of_pos_right d (s.np.trans ng)
  have gm:0<d.gcd m:=Nat.gcd_pos_of_pos_right d (s.lp.trans mg)
  have ln: d.gcd n≤2*s.N:=(Nat.le_of_dvd (s.np.trans ng) (Nat.gcd_dvd_right ..)).trans ng'
  have lm: d.gcd m≤2*s.L:=(Nat.le_of_dvd (s.lp.trans mg) (Nat.gcd_dvd_right ..)).trans mg'
  simp only [admissible,window,bucket,mem_filter,mem_Icc,gn,gm,ln,lm,true_and,and_true]
  by_cases h:n.Coprime m ∧ d∣n*m
  · obtain ⟨cop,dvd⟩:=h
    simp [cop,dvd,show 1≤d.gcd n from gn,show 1≤d.gcd m from gm,ite_and,bin_range ln,bin_range lm]
  · rcases not_and_or.mp h with h|h <;> simp [h]

end Partition
end QuadraticLargeSieve.HeathBrownDyadic.Separate
