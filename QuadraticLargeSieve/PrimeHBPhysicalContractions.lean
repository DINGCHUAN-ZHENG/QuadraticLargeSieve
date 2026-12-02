import QuadraticLargeSieve.PrimeHBWindowAssembly
import QuadraticLargeSieve.PrimeHBKernelDivisors

/-! The actual primitive-cofactor discrepancies in the pairwise Poisson
identity, evaluated on arbitrary two column windows. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition
open PrimitiveRows Windows

def Data.kernelContraction (s:Data) (a c:ℕ→ℂ) (t:ℕ→ℕ→ℕ→ℝ):ℂ:=
  ∑n∈s.P,∑m∈s.Q,if n.Coprime m then
    ∑b∈s.S,a n*c m*symbol b (n*m)*(kernelError (n*m) (t n m b):ℂ) else 0

private theorem actual_eq (s:Data) (a c:ℕ→ℂ) (t:ℕ→ℕ→ℕ→ℝ) (r:ℕ→ℕ→ℝ) (u v:ℝ)
    (pos:∀n∈s.P,∀m∈s.Q,∀b∈s.S,0<t n m b)
    (phase:∀n∈s.P,∀m∈s.Q,∀d∈(n*m).divisors,∀b∈s.S,
      t n m b*d=Real.exp (r d b+u*Real.log n+v*Real.log m)):
    s.kernelContraction a c t=s.signedKernel a c Quartic.rawR r u v:=by
  unfold Data.kernelContraction Data.signedKernel
  apply sum_congr rfl;intro n hn;apply sum_congr rfl;intro m hm
  by_cases co:n.Coprime m
  · rw [if_pos co,if_pos co,sum_comm (s:=(n*m).divisors) (t:=s.S)]
    apply sum_congr rfl;intro b hb
    simp only [kernelError,Complex.ofReal_sum,mul_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    apply sum_congr rfl;intro d hd
    have p:0<t n m b*d:=mul_pos (pos n hn m hm b hb) (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    have eq:=phase n hn m hm d hd b hb
    have lg:Real.log (t n m b*d)=r d b+u*Real.log n+v*Real.log m:=by rw [eq,Real.log_exp]
    rw [←lg,raw_evaluation p,Complex.ofReal_re]
    ring
  · rw [if_neg co,if_neg co]

theorem Data.direct_kernel_eq (s:Data) (a c:ℕ→ℂ) {M:ℝ} {g:ℕ} (mp:0<M) (gp:0<g):
    s.kernelContraction a c (fun _ _ b=>(g:ℝ)*Real.sqrt (b/M))=
      s.signedKernel a c Quartic.rawR (fun d b=>Real.log (directScale g M d b)) 0 0:=by
  apply actual_eq
  · intro n _ m _ b hb;have :0<b:=(metadata (s.rows hb)).1;positivity
  · intro n _ m _ d hd b hb
    have :0<b:=(metadata (s.rows hb)).1
    have :=Nat.pos_of_mem_divisors hd
    simp only [zero_mul,add_zero,directScale,Real.exp_log (show 0<(g:ℝ)*d*Real.sqrt (b/M) by positivity)]
    ring

theorem Data.reciprocal_kernel_eq (s:Data) (a c:ℕ→ℂ) {M:ℝ} {e:ℕ} (mp:0<M) (ep:0<e):
    s.kernelContraction (halfColumn a) (halfColumn c) (fun n m b=>Real.sqrt ((b:ℝ)*M/(e*n*m)))=
      s.signedKernel (halfColumn a) (halfColumn c) Quartic.rawR
        (fun d b=>Real.log (reciprocalScale e M d b)) (-1/2) (-1/2):=by
  apply actual_eq
  · intro n hn m hm b hb
    have :=s.np.trans (block_mem_exact.mp (s.left hn)).1
    have :=s.lp.trans (block_mem_exact.mp (s.right hm)).1
    have :0<b:=(metadata (s.rows hb)).1
    positivity
  · intro n hn m hm d hd b hb
    rw [reciprocal_argument ep (Nat.pos_of_mem_divisors hd) (metadata (s.rows hb)).1
      (s.np.trans (block_mem_exact.mp (s.left hn)).1) (s.lp.trans (block_mem_exact.mp (s.right hm)).1) mp,mul_comm]

end QuadraticLargeSieve.HeathBrownDyadic.Separate.Partition
