import SqrtDiffusion.Corrector.NovemberGaussianResidual
import SqrtDiffusion.Corrector.NovemberOverflowMoment

/-! Transfer the computed one-time posterior moment to the actual
reference coordinate law, before using the time integral. -/

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {h η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

set_option maxHeartbeats 1500000 in
theorem measurable_affineReference (mean : VectorPath 0 h ι) :
    Measurable (affineReference hh hη mean) := by
  have hp : Measurable (fun w : Unit × VectorPath 0 h ι => ((0:E), w.2)) :=
    measurable_const.prodMk measurable_snd
  exact measurable_const.add ((measurable_ouInput hh hη).comp hp)

set_option maxHeartbeats 1500000 in
theorem affineReference_residual_rpowMoment
    (s : ℝ) (mean : VectorPath 0 h ι) (t : Icc 0 h) (z cache disp vel : E)
    (hMean : mean t = gaussianReferenceMean η t.val z cache disp)
    {p S : ℝ} (hp : 0 < p)
    (hLp : let x := z+(Real.exp (lag η t.val)-1) • cache+disp
      MemLp (referenceResidual prior s η t.val x cache vel) (ENNReal.ofReal p) (stdGaussian E))
    (hBound : let x := z+(Real.exp (lag η t.val)-1) • cache+disp
      lpNorm (referenceResidual prior s η t.val x cache vel) (ENNReal.ofReal p) (stdGaussian E) ≤ S) :
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map (affineReference hh hη mean)
    let f := fun w : VectorPath 0 h ι =>
      ‖(1+η) • Channel.posteriorMean prior (s+t.val) (w t) -
        forcing η t.val cache (vel-Real.exp (lag η t.val) • cache)‖^p
    Integrable f G ∧ (∫ w, f w ∂G) ≤ S^p := by
  let v := lag η t.val
  let a := referenceTilt η t.val
  let x := z+(Real.exp v-1) • cache+disp
  let β := Real.exp v • cache
  let q := fun g : E => estimateQuery a x β g
  let f₀ := fun y : E =>
    ‖(1+η) • Channel.posteriorMean prior (s+t.val) y - forcing η t.val cache (vel-β)‖^p
  let ev := fun w : VectorPath 0 h ι => w t
  let G := ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map (affineReference hh hη mean)
  have hq : Measurable q := by unfold q estimateQuery; fun_prop
  have hph : Measurable (fun y => Channel.posteriorMean prior (s+t.val) y) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hf₀ : Measurable f₀ := by
    unfold f₀
    exact (((hph.const_smul (1+η)).sub measurable_const).norm).pow_const p
  have hev : Measurable ev := ContinuousMap.measurable_eval t
  have hlaw : G.map ev = (stdGaussian E).map q := by
    unfold G
    rw [Measure.map_map hev (measurable_affineReference hh hη mean)]
    exact affineReference_query_marginal hh hη mean t z cache disp hMean
  have hm : Integrable (f₀ ∘ q) (stdGaussian E) ∧
      (∫ w, (f₀ ∘ q) w ∂stdGaussian E) ≤ S^p :=
    moment_of_lpNorm_le (stdGaussian E) hp _ hLp hBound
  have hfG : Integrable f₀ (G.map ev) := by
    rw [hlaw, integrable_map_measure hf₀.aestronglyMeasurable hq.aemeasurable]
    exact hm.1
  change Integrable (f₀ ∘ ev) G ∧ (∫ w, (f₀ ∘ ev) w ∂G) ≤ S^p
  refine ⟨(integrable_map_measure hf₀.aestronglyMeasurable hev.aemeasurable).mp hfG,?_⟩
  change (∫ w, f₀ (ev w) ∂G) ≤ S^p
  rw [← integral_map hev.aemeasurable hf₀.aestronglyMeasurable,hlaw,
    integral_map hq.aemeasurable hf₀.aestronglyMeasurable]
  exact hm.2

end SqrtDiffusion.Corrector.November
