import SqrtDiffusion.Corrector.NovemberComputedReference
import SqrtDiffusion.Corrector.NovemberComputedField
import SqrtDiffusion.Corrector.NovemberGaussianPathMoment
import SqrtDiffusion.Corrector.NovemberPathOverflow

/-! The literal clipping energy under the Gaussian driven by the causal
predictor, with only the per-time posterior moment budget left to discharge. -/

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {r : ℕ} {h η : ℝ}

def computedReferenceResidual (prior : Measure E) [IsFiniteMeasure prior] (s η : ℝ)
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E) (N : ℕ)
    (t : ℝ) (y : E) : E :=
  (1+η) • Channel.posteriorMean prior (s+t) y -
    computedGuideForce m w z cache oracle N η t

theorem computedReferenceResidual_borel_local
    (prior : Measure E) [IsProbabilityMeasure prior] (hprior : MemLp id 2 prior) (s η h : ℝ)
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hweight : ∀ j, Continuous (w.weight j)) (N : ℕ) :
    Measurable (fun x : Icc 0 h × E => computedReferenceResidual prior s η m w z cache oracle N x.1 x.2) ∧
    IsLocallyBoundedDrift h (computedReferenceResidual prior s η m w z cache oracle N) := by
  let μ := computedGuideForce m w z cache oracle N η
  let f := fun (t : ℝ) (y : E) => (1+η) • Channel.posteriorMean prior (s+t) y
  have hf : Continuous (fun p : ℝ × E => f p.1 p.2) := by
    have hT : Continuous (fun p : ℝ × E => (s+p.1,p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    exact ((continuous_posteriorMean_joint prior hprior).comp hT).const_smul (1+η)
  have hJ : Continuous (fun p : Icc 0 h × E => f p.1 p.2) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hμ : Measurable μ := computedGuideForce_measurable m w z cache oracle hweight N η
  have hμ' : Measurable (fun p : Icc 0 h × E => μ p.1) :=
    hμ.comp (measurable_subtype_coe.comp measurable_fst)
  refine ⟨hJ.measurable.sub hμ',?_⟩
  obtain ⟨C,hC,hB⟩ := computedGuideForce_bounded m w z cache oracle hweight N η h
  have hG : IsLocallyBoundedDrift h (fun t y => f t y + (-μ t)) := by
    apply locallyBounded_add_bounded_time _ _ hf
    exact ⟨C,hC,fun t ht => by simpa only [norm_neg] using hB t ht⟩
  change IsLocallyBoundedDrift h (fun t y => f t y - μ t)
  simpa only [sub_eq_add_neg] using hG

set_option maxHeartbeats 2200000 in
theorem computedReference_overflow_of_lpNorm
    (prior : Measure E) [IsProbabilityMeasure prior] (hprior : MemLp id 2 prior) (s : ℝ)
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hweight : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N)
    {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    (hMom : ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag η t
      let x := glue m.time (causalPoint m w z cache oracle) z N v
      let vel := glue m.time (causalVelocity m w z cache oracle) 0 N v
      MemLp (referenceResidual prior s η t x cache vel) (ENNReal.ofReal p) (stdGaussian E) ∧
      lpNorm (referenceResidual prior s η t x cache vel) (ENNReal.ofReal p) (stdGaussian E) ≤ R/16) :
    let mean := computedGuidePath m w z cache oracle hzero hstep hweight hN hη.le hη1 hh hhN
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map (affineReference hh hη.le mean)
    let g := computedReferenceResidual prior s η m w z cache oracle N
    let b := fun u y => computedGuideForce m w z cache oracle N η u-η • y
    Integrable (exactClippingOverflow η R b g) G ∧
    (∫ a, exactClippingOverflow η R b g a ∂G) ≤ (1/η)*h*(R^2*(16:ℝ)^(-p)) := by
  let mean := computedGuidePath m w z cache oracle hzero hstep hweight hN hη.le hη1 hh hhN
  let G := ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map (affineReference hh hη.le mean)
  let g := computedReferenceResidual prior s η m w z cache oracle N
  let b := fun u y => computedGuideForce m w z cache oracle N η u-η • y
  let : IsProbabilityMeasure G :=
    (Measure.isProbabilityMeasure_map_iff (measurable_affineReference hh hη.le mean).aemeasurable).mpr inferInstance
  have hReg := computedReferenceResidual_borel_local prior hprior s η h m w z cache oracle hweight N
  apply exactClippingOverflow_of_pathMoments hh hη hR hp G b g hReg.1 hReg.2
  filter_upwards [hMom] with t ht
  intro ht'
  let v := lag η t
  let x := glue m.time (causalPoint m w z cache oracle) z N v
  let vel := glue m.time (causalVelocity m w z cache oracle) 0 N v
  let disp := x-euler z cache v
  have hx : z+(Real.exp v-1) • cache+disp = x := by
    change euler z cache v+(x-euler z cache v) = x
    abel
  have htM : mean ⟨t,ht'⟩ = gaussianReferenceMean η t z cache disp := rfl
  have hLp : MemLp (referenceResidual prior s η t (z+(Real.exp v-1) • cache+disp) cache vel)
      (ENNReal.ofReal p) (stdGaussian E) := by rw [hx]; exact ht.1
  have hBd : lpNorm (referenceResidual prior s η t (z+(Real.exp v-1) • cache+disp) cache vel)
      (ENNReal.ofReal p) (stdGaussian E) ≤ R/16 := by rw [hx]; exact ht.2
  have hprob : 0 < p := by linarith
  exact affineReference_residual_rpowMoment hh hη.le prior s mean ⟨t,ht'⟩ z cache disp vel
    htM hprob hLp hBd

end SqrtDiffusion.Corrector.November
