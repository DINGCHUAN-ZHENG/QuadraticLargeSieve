import QuadraticLargeSieve.PrimeHeathBrownAmplification
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Factorization.Basic

/-! Scale selection for the squarefree Jacobi norm. Consecutive disjoint
Bertrand intervals give arbitrarily many distinct prime dilations, while
the divisor product controls the fraction lost for each original index. -/
noncomputable section
open Finset Function
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem large_prime_overlap (P:Finset ℕ) {n K D:ℕ} (kn:1≤K)
    (pr:∀p∈P,p.Prime ∧ K≤p) (pos:0<n) (small:n<K^(D+1)):
    (P.filter (·∣n)).card≤D:=by
  classical
  let S:=P.filter (·∣n)
  have sub:S⊆n.primeFactors:=by
    intro p hp;exact Nat.mem_primeFactors.mpr ⟨(pr p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,pos.ne'⟩
  have div: (∏i∈S,i)∣n:=(prod_dvd_prod_of_subset S n.primeFactors id sub).trans (Nat.prod_primeFactors_dvd n)
  have low:K^S.card≤∏i∈S,i:=by
    simpa using prod_le_prod' (s:=S) (f:=fun _=>K) (g:=id) (fun p h=>(pr p (mem_filter.mp h).1).2)
  change S.card≤D
  by_contra! large
  exact (not_lt_of_ge ((pow_le_pow_right₀ kn large).trans (low.trans (Nat.le_of_dvd pos div)))) small

theorem bertrand_family (K T:ℕ) (kn:0<K):
    ∃P:Finset ℕ,P.card=T ∧ ∀p∈P,p.Prime ∧ K<p ∧ p≤2^T*K:=by
  classical
  let w (i:ℕ):=2^i*K
  have wn (i:ℕ):0<w i:=by dsimp [w];positivity
  choose prime pr lo high using fun i:ℕ=>Nat.exists_prime_lt_and_le_two_mul (w i) (wn i).ne'
  have mono:Monotone w:=fun i j h=>Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide:1≤(2:ℕ)) h)
  have high' (i:ℕ):prime i≤w (i+1):=(high i).trans_eq (by dsimp [w];ring)
  have increasing:StrictMono prime:=by
    intro i j h;exact ((high' i).trans (mono h)).trans_lt (lo j)
  let e:ℕ↪ℕ:=⟨prime,increasing.injective⟩
  refine ⟨(range T).map e,by simp,?_⟩
  intro p hp;obtain ⟨i,hi,rfl⟩:=mem_map.mp hp
  exact ⟨pr i,((show K=w 0 by simp [w]).le.trans (mono (Nat.zero_le i))).trans_lt (lo i),
    (high' i).trans (mono (mem_range.mp hi))⟩

/-- A uniform family of genuinely larger blocks, with the loss independent of
the row or column lengths. The factor depending on D only determines how far the
chosen prime can be from the requested scale K. -/
theorem scale_amplification (M N K D:ℕ) (k:2≤K) (cut:2*max M N<K^(D+1)):
    ∃p:ℕ,p.Prime ∧ K<p ∧ p≤2^(6*D+1)*K ∧ B M N≤4*B (p*M) N:=by
  classical
  obtain ⟨P,card,cond⟩:=bertrand_family K (6*D+1) (by omega)
  have odd (p:ℕ) (hp:p∈P):p.Prime ∧ Odd p:=by
    obtain ⟨pp,lo,_⟩:=cond p hp
    exact ⟨pp,pp.odd_of_ne_two (by omega)⟩
  have overlap (X:ℕ) (h:X≤max M N) (n:ℕ) (hn:n∈block X):(P.filter (·∣n)).card≤D:=by
    obtain ⟨l,r,_,_⟩:=block_mem_exact.mp hn
    exact large_prime_overlap P (by omega : 1≤K) (fun p hp=>⟨(cond p hp).1,(cond p hp).2.1.le⟩)
      (by omega) ((r.trans (Nat.mul_le_mul_left 2 h)).trans_lt cut)
  obtain ⟨p,mem,b⟩:=finite_scale_amplification M N D P odd (by omega)
    (overlap M (le_max_left ..)) (overlap N (le_max_right ..))
  exact ⟨p,(cond p mem).1,(cond p mem).2.1,(cond p mem).2.2,b⟩

end QuadraticLargeSieve.HeathBrownDyadic
