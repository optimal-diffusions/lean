import SqrtDiffusion.CurrentMatching.Stopped.SourceEntropy
import SqrtDiffusion.Diffusion.FilteredBrownianMoments

/-! The actual finite-variation residual has Brownian martingale increments
and bracket 2 eta times the identity, tested against every integrable past test. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local instance : DecidableEq ι:=Classical.decEq ι
variable {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}

def weakMartingalePart (hh : 0≤h) (x : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : Ω → VectorPath 0 h ι)
    (t : Icc 0 h) (omega : Ω) : EuclideanSpace ℝ ι :=
  X omega t-x-∫ u in (0:ℝ)..(t:ℝ),f u (forcingExtension hh (X omega) u)

theorem weakMartingalePart_eq_driver (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    ∀ᵐ omega ∂Q,∀ t : Icc 0 h,
      weakMartingalePart hh x f X t omega=Real.sqrt (2*eta) • B omega t := by
  filter_upwards [hsol.equation] with omega hEq t
  unfold weakMartingalePart
  rw [hEq t]
  module

theorem weakMartingalePart_coordinate_increment (hsol : IsWeakAdditiveSolution hh eta x f F Q B X)
    {s t : Icc 0 h} (hst : s≤t) (i : ι) (C : Ω → ℝ)
    (hC : Measurable[F s] C) (hiC : Integrable C Q) :
    Integrable (fun omega => C omega*(weakMartingalePart hh x f X t omega i-
      weakMartingalePart hh x f X s omega i)) Q ∧
    (∫ omega,C omega*(weakMartingalePart hh x f X t omega i-
      weakMartingalePart hh x f X s omega i) ∂Q)=0 := by
  have H:=hsol.brownian.coordinate_crossTerm hst i C hC hiC
  have he : (fun omega => C omega*(weakMartingalePart hh x f X t omega i-
      weakMartingalePart hh x f X s omega i))=ᵐ[Q]
      fun omega => Real.sqrt (2*eta)*(C omega*(B omega t i-B omega s i)) := by
    filter_upwards [weakMartingalePart_eq_driver hsol] with omega hM
    rw [hM t,hM s]
    simp only [PiLp.smul_apply,smul_eq_mul]
    ring
  refine ⟨(H.1.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,H.2,mul_zero]

theorem weakMartingalePart_quadratic_increment (heta : 0≤eta)
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X)
    {s t : Icc 0 h} (hst : s≤t) (i j : ι) (C : Ω → ℝ)
    (hC : Measurable[F s] C) (hiC : Integrable C Q) :
    Integrable (fun omega => C omega*(weakMartingalePart hh x f X t omega i-
      weakMartingalePart hh x f X s omega i)*(weakMartingalePart hh x f X t omega j-
      weakMartingalePart hh x f X s omega j)) Q ∧
    (∫ omega,C omega*(weakMartingalePart hh x f X t omega i-
      weakMartingalePart hh x f X s omega i)*(weakMartingalePart hh x f X t omega j-
      weakMartingalePart hh x f X s omega j) ∂Q)=
      (2*eta)*(∫ omega,C omega ∂Q)*(if i=j then (t:ℝ)-s else 0) := by
  have H:=hsol.brownian.quadratic_crossTerm hst i j C hC hiC
  have hsqrt : Real.sqrt (2*eta)^2=2*eta:=Real.sq_sqrt (by positivity)
  have he : (fun omega => C omega*(weakMartingalePart hh x f X t omega i-
      weakMartingalePart hh x f X s omega i)*(weakMartingalePart hh x f X t omega j-
      weakMartingalePart hh x f X s omega j))=ᵐ[Q]
      fun omega => (2*eta)*(C omega*(B omega t i-B omega s i)*(B omega t j-B omega s j)) := by
    filter_upwards [weakMartingalePart_eq_driver hsol] with omega hM
    rw [hM t,hM s]
    simp only [PiLp.smul_apply,smul_eq_mul]
    calc
      _ = Real.sqrt (2*eta)^2*(C omega*(B omega t i-B omega s i)*(B omega t j-B omega s j)) := by ring
      _ = _ := by rw [hsqrt]
  refine ⟨(H.1.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,H.2]
  ring

end SqrtDiffusion.CurrentMatching.Stopped
