import QuadraticLargeSieve.PrimeDyadicSubmatrix

/-! Recovery of Heath-Brown's rectangular cutoff from the actual dyadic
Jacobi operator. The coefficient at 1 and both partial end blocks are included. -/
noncomputable section
open Finset
namespace QuadraticLargeSieve.HeathBrownDyadic

theorem piece_sum {R:Type*} [AddCommMonoid R] (X:ℕ) (f:ℕ→R):
    ∑ i∈range (count X), ∑ n∈piece X i,f n=∑ n∈oddSquarefree X,f n :=
  sum_fiberwise_of_maps_to (fun _ h=>valid_bin h) f

private theorem sum_norm_sq (s:Finset ℕ) (f:ℕ→ℂ):
    ‖∑ j∈s,f j‖^2≤(s.card:ℝ)*(∑ j∈s,‖f j‖^2):=by
  have cs:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) s (fun _=>1) (fun j=>‖f j‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _=>norm_nonneg _))).mpr (norm_sum_le s f)).trans cs

theorem row_pieces (t:Finset ℕ) (N:ℕ) (a:ℕ→ℂ):
    normSq t (transform (oddSquarefree N) a)≤
      (count N:ℝ)*∑ j∈range (count N),normSq t (transform (piece N j) a):=by
  have point (m:ℕ):‖transform (oddSquarefree N) a m‖^2≤
      (count N:ℝ)*(∑j∈range (count N),‖transform (piece N j) a m‖^2):=by
    have eq:∑j∈range (count N),transform (piece N j) a m=transform (oddSquarefree N) a m:=
      piece_sum N (fun n=>a n*symbol n m)
    rw [←eq]
    simpa only [card_range] using sum_norm_sq (range (count N)) (fun j=>transform (piece N j) a m)
  unfold normSq
  exact (sum_le_sum (fun m _=>point m)).trans_eq (by rw [←mul_sum,sum_comm])

theorem cutoff_from_pieces (δ C:ℝ) (d:0≤δ) (c:1≤C)
    (hb:∀M N:ℕ,0<M→0<N→B M N≤C*((M:ℝ)*N)^δ*((M:ℝ)+N))
    {M N:ℕ} (pm:0<M) (pn:0<N) (a:ℕ→ℂ):
    normSq (oddSquarefree M) (transform (oddSquarefree N) a)≤
      (count M:ℝ)*(count N:ℝ)*(C*((M:ℝ)*N)^δ*((M:ℝ)+N))*normSq (oddSquarefree N) a:=by
  let K:=C*((M:ℝ)*N)^δ*((M:ℝ)+N)
  have cols:∑j∈range (count N),normSq (piece N j) a=normSq (oddSquarefree N) a:=
    piece_sum N (fun n=>‖a n‖^2)
  have row (i:ℕ):normSq (piece M i) (transform (oddSquarefree N) a)≤
      (count N:ℝ)*(K*normSq (oddSquarefree N) a):=by
    apply (row_pieces _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←cols,mul_sum]
    exact sum_le_sum (fun j _=>piece_estimate δ C d c hb pm pn i j a)
  have rows:∑i∈range (count M),normSq (piece M i) (transform (oddSquarefree N) a)=
      normSq (oddSquarefree M) (transform (oddSquarefree N) a):=piece_sum M _
  rw [←rows]
  apply (sum_le_sum (fun i (_:i∈range (count M))=>row i)).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul];dsimp [K];ring

theorem heathBrown_of_blocks (h:BlockBound):HeathBrown:=by
  intro ε e
  let δ:=ε/2
  have d:0<δ:=by dsimp [δ];positivity
  obtain ⟨C,c,b⟩:=h δ d
  obtain ⟨D,pD,bd⟩:=count_bound δ d
  let A:=max 1 C
  have a1:1≤A:=le_max_left _ _
  have ap:0<A:=lt_of_lt_of_le zero_lt_one a1
  refine ⟨D^2*A,by positivity,fun M N pm pn a=>?_⟩
  have up:∀M N:ℕ,0<M→0<N→B M N≤A*((M:ℝ)*N)^δ*((M:ℝ)+N):=by
    intro M N m n;exact (b M N m n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  have bins:(count M:ℝ)*(count N:ℝ)≤D^2*((M:ℝ)*N)^δ:=by
    apply (mul_le_mul (bd M pm) (bd N pn) (by positivity) (by positivity)).trans_eq
    rw [Real.mul_rpow (by positivity) (by positivity)];ring
  apply (cutoff_from_pieces δ A d.le a1 up pm pn a).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  apply (mul_le_mul_of_nonneg_right bins (by positivity:A*((M:ℝ)*N)^δ*((M:ℝ)+N)≥0)).trans_eq
  have eq:ε=δ+δ:=by dsimp [δ];ring
  rw [eq,Real.rpow_add (by positivity:(0:ℝ)<M*N)];ring

theorem heathBrown_of_improvement (start:Growth 2) (step:improves):HeathBrown:=
  heathBrown_of_blocks (sharp_of_improvement start step)
end QuadraticLargeSieve.HeathBrownDyadic
