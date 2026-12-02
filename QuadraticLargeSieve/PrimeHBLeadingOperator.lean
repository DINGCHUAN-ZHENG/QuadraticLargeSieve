import QuadraticLargeSieve.PrimeHeathBrownDescent
import QuadraticLargeSieve.PrimeHBGramRectangle

/-! Rectangular cutoff for the original Jacobi operator, keeping the
asymmetric input exponent on its column variable. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic.Leading

private theorem fixed_piece {M N:ℕ} (i j:ℕ) {C:ℝ} (m:(M:ℝ)≤C) (n:(N:ℝ)≤C)
    (c:0≤C) (bounds:∀x≤M,∀y≤N,0<x→0<y→B x y≤C) (a:ℕ→ℂ):
    normSq (piece M i) (transform (piece N j) a)≤C*normSq (piece N j) a := by
  have unit (X:ℕ):((piece X 0).card:ℝ)≤1:=by exact_mod_cast (by simpa using card_le_card (piece_zero (X:=X)) : (piece X 0).card≤1)
  cases i with
  | zero=>
    apply (naive _ _ a).trans;apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
    exact ((mul_le_of_le_one_left (Nat.cast_nonneg _) (unit M)).trans (by exact_mod_cast piece_card N j)).trans n
  | succ i=>
    cases j with
    | zero=>
      apply (naive _ _ a).trans;apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
      exact ((mul_le_of_le_one_right (Nat.cast_nonneg _) (unit N)).trans (by exact_mod_cast piece_card M (i+1))).trans m
    | succ j=>
      rcases (piece M (i+1)).eq_empty_or_nonempty with z|hm
      · rw [z];simp only [normSq,sum_empty];exact mul_nonneg c (sum_nonneg (fun _ _=>sq_nonneg _))
      rcases (piece N (j+1)).eq_empty_or_nonempty with z|hn
      · rw [z];simp [normSq,transform]
      exact (submatrix (piece_block _ _) (piece_block _ _) a).trans (mul_le_mul_of_nonneg_right
        (bounds _ (nonempty_scale hm) _ (nonempty_scale hn) (by positivity) (by positivity)) (energy_nonneg ..))

theorem fixed_cutoff {M N:ℕ} {C:ℝ} (m:(M:ℝ)≤C) (n:(N:ℝ)≤C) (c:0≤C)
    (bounds:∀x≤M,∀y≤N,0<x→0<y→B x y≤C) (a:ℕ→ℂ):
    normSq (oddSquarefree M) (transform (oddSquarefree N) a)≤
      ((count M:ℝ)*count N*C)*normSq (oddSquarefree N) a := by
  have cols:∑j∈range (count N),normSq (piece N j) a=normSq (oddSquarefree N) a:=piece_sum N _
  have row (i:ℕ):normSq (piece M i) (transform (oddSquarefree N) a)≤
      (count N:ℝ)*(C*normSq (oddSquarefree N) a):=by
    apply (row_pieces _ _ _).trans;apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←cols,mul_sum];exact sum_le_sum (fun j _=>fixed_piece i j m n c bounds a)
  have allr:∑i∈range (count M),normSq (piece M i) (transform (oddSquarefree N) a)=
      normSq (oddSquarefree M) (transform (oddSquarefree N) a):=piece_sum M _
  rw [←allr];apply (sum_le_sum (fun i (_:i∈range (count M))=>row i)).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul];ring

theorem odd_operator {ξ ε:ℝ} (xi:1≤ξ) (G:Growth ξ) (ep:0<ε) :
    ∃A:ℝ,0<A ∧ ∀(U H:ℕ),0<U→0<H→∀(S:Finset ℕ),S⊆oddSquarefree H→∀a:ℕ→ℂ,
    normSq (oddSquarefree U) (transpose S a)≤A*((U:ℝ)*H)^ε*((U:ℝ)+(H:ℝ)^ξ)*normSq S a := by
  let δ:=ε/2
  have dp:0<δ:=by dsimp [δ];positivity
  obtain ⟨C,cp,g⟩:=G δ dp
  obtain ⟨L,lp,bins⟩:=count_bound δ dp
  let A:=max 1 (2*C)
  have a1:1≤A:=le_max_left ..
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨L^2*A,by positivity,?_⟩
  intro U H up hp S sub a
  have u1:1≤(U:ℝ):=by exact_mod_cast up
  have h1:1≤(H:ℝ):=by exact_mod_cast hp
  let Z:ℝ:=(U:ℝ)*H
  have zp:0<Z:=mul_pos (by exact_mod_cast up) (by exact_mod_cast hp)
  have zz:1≤Z^δ:=Real.one_le_rpow (one_le_mul_of_one_le_of_one_le u1 h1) dp.le
  let C':=A*Z^δ*((U:ℝ)+(H:ℝ)^ξ)
  have f1:1≤A*Z^δ:=one_le_mul_of_one_le_of_one_le a1 zz
  have m:(U:ℝ)≤C':=le_mul_of_one_le_left (by positivity) f1 |>.trans' (le_add_of_nonneg_right (by positivity))
  have n:(H:ℝ)≤C':=by
    have high:(H:ℝ)≤(H:ℝ)^ξ:=by simpa using Real.rpow_le_rpow_of_exponent_le h1 xi
    exact high.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_mul_of_one_le_left (by positivity) f1))
  have non:0≤C':=(Nat.cast_nonneg _).trans m
  have bound (x:ℕ) (xh:x≤H) (y:ℕ) (yu:y≤U) (xp:0<x) (yp:0<y):B x y≤C':=by
    have sc:((y:ℝ)*x)^δ≤Z^δ:=Real.rpow_le_rpow (by positivity) (mul_le_mul (by exact_mod_cast yu) (by exact_mod_cast xh) (by positivity) (by positivity)) dp.le
    have width:(y:ℝ)+(x:ℝ)^ξ≤(U:ℝ)+(H:ℝ)^ξ:=add_le_add (by exact_mod_cast yu)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast xh) (by linarith))
    apply (B_symmetry x y).trans;apply (mul_le_mul_of_nonneg_left (g y x yp xp) (by norm_num:0≤(2:ℝ))).trans
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul (mul_le_mul (le_max_right ..) sc (by positivity) ap.le) width (by positivity) (by positivity)
  have total:∀u:ℕ→ℂ,normSq S (transform (oddSquarefree U) u)≤
          ((count H:ℝ)*count U*C')*normSq (oddSquarefree U) u:=
    fun u=>(energy_subset sub _).trans (fixed_cutoff n m non bound u)
  apply (transposition _ _ _ (by positivity) total a).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
  have binw:(count H:ℝ)*count U≤L^2*Z^δ:=by
    apply (mul_le_mul (bins H hp) (bins U up) (by positivity) (by positivity)).trans_eq
    dsimp [Z];rw [Real.mul_rpow (by positivity) (by positivity)];ring
  apply (mul_le_mul_of_nonneg_right binw non).trans_eq
  have pow:Z^δ*Z^δ=Z^ε:=by rw [←Real.rpow_add zp];congr 1;dsimp [δ];ring
  dsimp only [C'];change _=L^2*A*Z^ε*_;rw [←pow];ring

theorem odd_operator_rows {ξ ε:ℝ} (xi:1≤ξ) (G:Growth ξ) (ep:0<ε) :
    ∃A:ℝ,0<A ∧ ∀(U H:ℕ),0<U→0<H→∀(S:Finset ℕ),S⊆oddSquarefree H→∀a:ℕ→ℂ,
    normSq (oddSquarefree U) (transpose S a)≤A*((U:ℝ)*H)^ε*((H:ℝ)+(U:ℝ)^ξ)*normSq S a := by
  let δ:=ε/2
  have dp:0<δ:=by dsimp [δ];positivity
  obtain ⟨C,cp,g⟩:=G δ dp
  obtain ⟨L,lp,bins⟩:=count_bound δ dp
  let A:=max 1 C
  have a1:1≤A:=le_max_left ..
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨L^2*A,by positivity,?_⟩
  intro U H up hp S sub a
  have u1:1≤(U:ℝ):=by exact_mod_cast up
  have h1:1≤(H:ℝ):=by exact_mod_cast hp
  let Z:ℝ:=(U:ℝ)*H
  have zp:0<Z:=mul_pos (by exact_mod_cast up) (by exact_mod_cast hp)
  have zz:1≤Z^δ:=Real.one_le_rpow (one_le_mul_of_one_le_of_one_le u1 h1) dp.le
  let C':=A*Z^δ*((H:ℝ)+(U:ℝ)^ξ)
  have f1:1≤A*Z^δ:=one_le_mul_of_one_le_of_one_le a1 zz
  have n:(H:ℝ)≤C':=le_mul_of_one_le_left (by positivity) f1 |>.trans' (le_add_of_nonneg_right (by positivity))
  have m:(U:ℝ)≤C':=by
    have high:(U:ℝ)≤(U:ℝ)^ξ:=by simpa using Real.rpow_le_rpow_of_exponent_le u1 xi
    exact high.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_mul_of_one_le_left (by positivity) f1))
  have non:0≤C':=(Nat.cast_nonneg _).trans m
  have bound (x:ℕ) (xh:x≤H) (y:ℕ) (yu:y≤U) (xp:0<x) (yp:0<y):B x y≤C':=by
    have sc:((x:ℝ)*y)^δ≤Z^δ:=Real.rpow_le_rpow (by positivity) (by dsimp [Z];rw [mul_comm (U:ℝ)];exact mul_le_mul (by exact_mod_cast xh) (by exact_mod_cast yu) (by positivity) (by positivity)) dp.le
    have width:(x:ℝ)+(y:ℝ)^ξ≤(H:ℝ)+(U:ℝ)^ξ:=add_le_add (by exact_mod_cast xh)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast yu) (by linarith))
    apply (g x y xp yp).trans
    exact mul_le_mul (mul_le_mul (le_max_right ..) sc (by positivity) ap.le) width (by positivity) (by positivity)
  have total:∀u:ℕ→ℂ,normSq S (transform (oddSquarefree U) u)≤
          ((count H:ℝ)*count U*C')*normSq (oddSquarefree U) u:=
    fun u=>(energy_subset sub _).trans (fixed_cutoff n m non bound u)
  apply (transposition _ _ _ (by positivity) total a).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg ..)
  have binw:(count H:ℝ)*count U≤L^2*Z^δ:=by
    apply (mul_le_mul (bins H hp) (bins U up) (by positivity) (by positivity)).trans_eq
    dsimp [Z];rw [Real.mul_rpow (by positivity) (by positivity)];ring
  apply (mul_le_mul_of_nonneg_right binw non).trans_eq
  have pow:Z^δ*Z^δ=Z^ε:=by rw [←Real.rpow_add zp];congr 1;dsimp [δ];ring
  dsimp only [C'];change _=L^2*A*Z^ε*_;rw [←pow];ring

end QuadraticLargeSieve.HeathBrownDyadic.Leading
