import SqrtDiffusion.Predictor.NovemberSignedJacobian
import SqrtDiffusion.Predictor.NovemberSignedJensen

/-! The exact two fluxes in the signed transport and their posterior
Jensen bound for the actual finite Picard potential. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def signedPicardDivergence (s : ℝ) (t : ℂ) (σ : ℝ) (n : ℕ) (z : E) : ℝ :=
  (realStartJacobianMatrix (fderiv ℝ (signedPicardDisplacement prior s t σ n) z)).trace

def signedPicardFlux (s : ℝ) (t : ℂ) (σ β : ℝ) (n : ℕ) (z x : E) : ℝ :=
  let A := signedComplexValue σ (Complex.exp t-1)
  let b := signedComplexValue σ ((Complex.exp t-1)^2)/2
  let d := signedPicardDisplacement prior s t σ n z
  let U := Channel.posteriorFluctuation prior s z x
  let w := z-Real.exp s • x
  let tr := Matrix.trace (channelCovarianceMatrix prior s z)
  A*(⟪w,U⟫+tr)+b*(tr-‖U‖^2)+β*(⟪d,w⟫-signedPicardDivergence prior s t σ n z)

private def signedComplexCLM (σ : ℝ) : ℂ →L[ℝ] ℝ := Complex.reCLM+σ • Complex.imCLM

private theorem signedComplexCLM_apply (σ : ℝ) (c : ℂ) :
    signedComplexCLM σ c = signedComplexValue σ c := rfl

/-- The two signed flux squares control the actual signed exponential moment
at each fixed start, without canceling any positive probability weight. -/
theorem integrable_exp_signedPicardLikelihood_le_fluxes (s : ℝ) (t : ℂ)
    (σ p : ℝ) (n : ℕ) (z : E)
    (hInt : ∀ β ∈ ({-1,1}:Set ℝ),
      Integrable (fun x => Real.exp (p*signedPicardFlux prior s t σ β n z x))
        (Channel.posterior prior s z) ∧
      Integrable (fun x => Real.exp (2*p*signedPicardFlux prior s t σ β n z x))
        (Channel.posterior prior s z)) :
    Integrable (fun x => Real.exp (p*signedComplexValue σ (centeredLikelihood prior s z
      (t,centeredPicardIterate prior s z n t) x))) (Channel.posterior prior s z) ∧
    (∫ x, Real.exp (p*signedComplexValue σ (centeredLikelihood prior s z
        (t,centeredPicardIterate prior s z n t) x)) ∂Channel.posterior prior s z) ≤
      ((∫ x, Real.exp (2*p*signedPicardFlux prior s t σ 1 n z x)
          ∂Channel.posterior prior s z) +
        (∫ x, Real.exp (2*p*signedPicardFlux prior s t σ (-1) n z x)
          ∂Channel.posterior prior s z))/2 := by
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let m := Channel.posteriorMean prior s z
  let d := signedPicardDisplacement prior s t σ n z
  let D := signedPicardDivergence prior s t σ n z
  let B (x : E) := signedComplexValue σ
    (centeredLikelihood prior s z (t,centeredPicardIterate prior s z n t) x)
  let A (x : E) := B x-⟪d,U x⟫
  let V (x : E) := ⟪d,z-Real.exp s • x⟫-D
  let C := ⟪d,z-m⟫-D
  have hV (x : E) : V x = C-⟪d,U x⟫ := by
    have he : z-Real.exp s • x = z-m-U x := by
      dsimp [U,Channel.posteriorFluctuation,m]
      abel
    unfold V C
    rw [he,inner_sub_right]
    ring
  have hU := integrable_channelComplexTilt_signal prior s z
  have hMean := integral_channelComplexTilt_signal prior s z
  have hDu : Integrable (fun x => ⟪d,U x⟫) μ := (innerSL ℝ d).integrable_comp hU
  have hDu0 : (∫ x, ⟪d,U x⟫ ∂μ) = 0 := by
    change (∫ x, (innerSL ℝ d) (U x) ∂μ) = 0
    rw [(innerSL ℝ d).integral_comp_comm hU,hMean,map_zero]
  obtain ⟨hBci,hBc0⟩ := centeredLikelihood_integrable_integral_zero prior s z
    (t,centeredPicardIterate prior s z n t)
  have hBi : Integrable B μ := (signedComplexCLM σ).integrable_comp hBci
  have hB0 : (∫ x, B x ∂μ) = 0 := by
    change (∫ x, signedComplexCLM σ
      (centeredLikelihood prior s z (t,centeredPicardIterate prior s z n t) x) ∂μ) = _
    rw [ContinuousLinearMap.integral_comp_comm _ hBci,hBc0,map_zero]
  have hAi : Integrable A μ := hBi.sub hDu
  have hA0 : (∫ x, A x ∂μ) = 0 := by unfold A; rw [integral_sub hBi hDu,hB0,hDu0,sub_self]
  have hVi : Integrable V μ := by
    rw [show V = (fun x => C-⟪d,U x⟫) from funext hV]
    exact (integrable_const C).sub hDu
  have hVm : (∫ x, V x ∂μ) = C := by simp_rw [hV]; rw [integral_sub (integrable_const C) hDu,hDu0]; simp
  have hEq (x : E) : A x - V x + (∫ y, V y ∂μ) = B x := by
    rw [hV,hVm]
    unfold A
    ring
  have hFlux (β : ℝ) (x : E) :
      signedPicardFlux prior s t σ β n z x = A x+β*V x := by
    unfold signedPicardFlux A B V
    rw [signed_centeredLikelihood_eq_flux]
    dsimp only [d,U,D,signedPicardDisplacement]
    ring
  obtain ⟨hp,h2p⟩ := hInt 1 (by simp)
  obtain ⟨hm,h2m⟩ := hInt (-1) (by simp)
  simp only [hFlux,one_mul,neg_one_mul,← sub_eq_add_neg] at hp h2p hm h2m
  have hh := integral_centeredExp_le_fluxSquares A V p hAi hVi hA0 hp hm h2p h2m
  simp_rw [hEq] at hh
  refine ⟨?_,?_⟩
  · change Integrable (fun x => Real.exp (p*B x)) μ
    have he (x : E) : Real.exp (p*B x) =
        Real.exp (p*(∫ y, V y ∂μ)) * Real.exp (p*(A x-V x)) := by
      rw [← Real.exp_add,← hEq x]
      congr 1
      ring
    simp_rw [he]
    exact hm.const_mul _
  · simpa only [hFlux,one_mul,neg_one_mul,← sub_eq_add_neg] using hh


end SqrtDiffusion.Predictor.NovemberCausal
