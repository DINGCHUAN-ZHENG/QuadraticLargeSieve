import QuadraticLargeSieve.PrimePaley
/-! The sharp product-field Paley bound for a tent weight. The interval
restriction is taken after passage from the integers by Chinese remaindering. -/
noncomputable section
open Set Function Finset
namespace QuadraticLargeSieve.Paley

variable {F G : Type*} [Field F] [Fintype F] [DecidableEq F]
variable [Field G] [Fintype G] [DecidableEq G]

def kernel (u v : F×G) := ch (u.1-v.1)*ch (u.2-v.2)
def combined (f : F×G→ℝ) (u:F×G) := ∑v:F×G,kernel u v*f v

theorem combined_eq (f : F×G→ℝ) (a:F) (b:G) :
    combined f (a,b)=transform (fun y:G=>transform (fun x:F=>f (x,y)) a) b := by
  unfold combined transform kernel
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply sum_congr rfl;intro y _
  rw [mul_sum];apply sum_congr rfl;intro x _;ring

theorem combined_energy (hf : ringChar F≠2) (hg : ringChar G≠2) (f : F×G→ℝ) :
    ∑u:F×G, (combined f u)^2 ≤ (Fintype.card F:ℝ)*Fintype.card G*∑v:F×G,(f v)^2 := by
  calc
    _ = ∑a:F,∑b:G,(transform (fun y:G=>transform (fun x:F=>f (x,y)) a) b)^2 := by
      rw [Fintype.sum_prod_type];simp only [combined_eq]
    _ ≤ ∑a:F,(Fintype.card G:ℝ)*∑b:G,(transform (fun x:F=>f (x,b)) a)^2 :=
      sum_le_sum (fun a _=>energy_le hg _)
    _ = (Fintype.card G:ℝ)*∑b:G,∑a:F,(transform (fun x:F=>f (x,b)) a)^2 := by rw [←mul_sum,Finset.sum_comm]
    _ ≤ (Fintype.card G:ℝ)*∑b:G,(Fintype.card F:ℝ)*∑a:F,(f (a,b))^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun b _=>energy_le hf _)) (by positivity)
    _ = _ := by rw [←mul_sum,Fintype.sum_prod_type,Finset.sum_comm];ring

theorem tent (hf : ringChar F≠2) (hg : ringChar G≠2) (s : Finset (F×G)) :
    |∑a∈s,∑b∈s,kernel a b| ≤ Real.sqrt ((Fintype.card F:ℝ)*Fintype.card G)*s.card := by
  classical
  let f (u:F×G):ℝ:=if u∈s then 1 else 0
  have csq : (∑u:F×G,(f u)^2)=(s.card:ℝ) := by simp [f,ite_pow]
  have eval (a:F×G) : combined f a=∑b∈s,kernel a b:=by simp [combined,f,mul_ite,←sum_filter]
  have cs:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) s (fun _=>1) (combined f)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have dom : ∑a∈s,(combined f a)^2≤∑a:F×G,(combined f a)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
  have eg := combined_energy hf hg f;rw [csq] at eg
  have bound:=cs.trans (mul_le_mul_of_nonneg_left (dom.trans eg) (Nat.cast_nonneg s.card))
  simp_rw [eval] at bound
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  convert bound using 1 <;> ring

theorem tent_injective {n:ℕ} (hf : ringChar F≠2) (hg : ringChar G≠2) (e : Fin n ↪ F×G) :
    |∑a:Fin n,∑b:Fin n,kernel (e a) (e b)|≤Real.sqrt ((Fintype.card F:ℝ)*Fintype.card G)*n := by
  simpa [sum_map] using tent hf hg (univ.map e)

end QuadraticLargeSieve.Paley
