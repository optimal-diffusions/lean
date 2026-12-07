import SqrtDiffusion.Posterior.ComplexMatrixProductNorm
import SqrtDiffusion.Posterior.EulerTiltExponent

/-! # Holomorphic bilinear vector and matrix trace pairings

Conjugation is used only to prove the norm bound, never in the scalar
expression. The real matrix restriction preserves the order of composition.
-/
noncomputable section
namespace SqrtDiffusion.Posterior
open scoped BigOperators RealInnerProductSpace ComplexConjugate
variable {ι : Type*} [Fintype ι]

def complexBilinearDot (x y : EuclideanSpace ℂ ι) : ℂ := ∑ i,x i*y i

theorem complexBilinearDot_eq_inner (x y : EuclideanSpace ℂ ι) :
    complexBilinearDot x y=inner ℂ (conjugateEuclideanVector x) y := by
  simp [complexBilinearDot,EuclideanSpace.inner_eq_star_dotProduct,conjugateEuclideanVector,dotProduct,mul_comm]

theorem norm_complexBilinearDot_le (x y : EuclideanSpace ℂ ι) :
    ‖complexBilinearDot x y‖≤‖x‖*‖y‖ := by
  rw [complexBilinearDot_eq_inner]
  simpa only [norm_conjugateEuclideanVector] using norm_inner_le_norm (conjugateEuclideanVector x) y

theorem complexBilinearDot_real (x y : EuclideanSpace ℝ ι) :
    complexBilinearDot (realEuclideanComplexification x) (realEuclideanComplexification y)=(⟪x,y⟫:ℂ) := by
  simp [complexBilinearDot,realEuclideanComplexification,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]

theorem differentiableOn_complexBilinearDot {U : Set ℂ} {x y : ℂ → EuclideanSpace ℂ ι}
    (hx : DifferentiableOn ℂ x U) (hy : DifferentiableOn ℂ y U) :
    DifferentiableOn ℂ (fun u => complexBilinearDot (x u) (y u)) U := by
  have hs := DifferentiableOn.sum (u := Finset.univ) (A := fun i u => x u i*y u i)
    (fun i _ => ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hx).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hy))
  convert hs using 1
  ext u
  simp only [complexBilinearDot,Finset.sum_apply]

def complexTracePair (A B : EuclideanSpace ℂ (ι×ι)) : ℂ := ∑ p,A p*B (p.2,p.1)

theorem norm_complexTracePair_le (A B : EuclideanSpace ℂ (ι×ι)) :
    ‖complexTracePair A B‖≤‖A‖*‖B‖ := by
  let Bt : EuclideanSpace ℂ (ι×ι) := WithLp.toLp 2 (fun p => B (p.2,p.1))
  have hn : ‖Bt‖=‖B‖ := by
    have hs : ‖Bt‖^2=‖B‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      change (∑ p : ι×ι,‖B (p.2,p.1)‖^2)=∑ p : ι×ι,‖B p‖^2
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_comm
    nlinarith [norm_nonneg Bt,norm_nonneg B]
  exact (norm_complexBilinearDot_le A Bt).trans_eq (by rw [hn])

theorem differentiableOn_complexTracePair {U : Set ℂ} {A B : ℂ → EuclideanSpace ℂ (ι×ι)}
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U) :
    DifferentiableOn ℂ (fun u => complexTracePair (A u) (B u)) U := by
  have hs := DifferentiableOn.sum (u := Finset.univ) (A := fun p u => A u p*B u (p.2,p.1))
    (fun p _ => ((EuclideanSpace.proj (𝕜 := ℂ) p).differentiable.comp_differentiableOn hA).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) (p.2,p.1)).differentiable.comp_differentiableOn hB))
  convert hs using 1
  ext u
  simp only [complexTracePair,Finset.sum_apply]

variable [DecidableEq ι]

theorem complexTracePair_real (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    complexTracePair (clmComplexEuclidean A) (clmComplexEuclidean B)=(Channel.operatorTrace (A.comp B):ℂ) := by
  rw [← trace_clmMatrix,clmMatrix_comp]
  simp [complexTracePair,clmComplexEuclidean,complexMatrixEuclidean,Fintype.sum_prod_type,
    Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

end SqrtDiffusion.Posterior
