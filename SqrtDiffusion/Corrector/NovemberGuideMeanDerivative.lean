import SqrtDiffusion.Corrector.NovemberReferenceQuery
import SqrtDiffusion.Predictor.NovemberCausalPhysical
import SqrtDiffusion.Predictor.NovemberRemainingDriftFullRange

/-! Differentiation of the actual guide mean on the warped causal cells,
with a separate endpoint proof at eta=1 that does not branch the sampler. -/

open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Corrector.November

open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def guidingMeanFromDisplacement (η : ℝ) (z cache : E) (D : ℝ → E) (τ : ℝ) : E :=
  gaussianReferenceMean η τ z cache (D (lag η τ))

theorem guideMean_hasDerivAt (η τ : ℝ) (z cache : E) (D : ℝ → E) (d : E)
    (hD : HasDerivAt D d (lag η τ)) :
    HasDerivAt (guidingMeanFromDisplacement η z cache D)
      (forcing η τ cache d-η • guidingMeanFromDisplacement η z cache D τ) τ := by
  have ht : HasDerivAt (lag η) (1-η) τ := by
    unfold lag
    simpa using (hasDerivAt_id τ).const_mul (1-η)
  have he : HasDerivAt (fun t : ℝ => Real.exp (-η*t))
      (Real.exp (-η*τ)*(-η)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-η)).exp
  have he2 : HasDerivAt Real.exp (Real.exp τ) τ := Real.hasDerivAt_exp τ
  have hd := hD.scomp τ ht
  have hc := (he.smul_const z).add ((he2.sub he).smul_const cache)
  have hall := hc.add (he.smul hd)
  convert hall using 1
  · rfl
  · unfold forcing guidingMeanFromDisplacement gaussianReferenceMean scale
    rw [← Real.exp_neg]
    simp only [smul_add,smul_smul,sub_smul,neg_mul,Function.comp_apply]
    module

/-- In the revised full-range interface the lag is exactly zero at eta=1.
This proof needs only the initial displacement, not a derivative there. -/
theorem guideMean_hasDerivAt_one (τ : ℝ) (z cache : E) (D : ℝ → E) :
    HasDerivAt (guidingMeanFromDisplacement 1 z cache D)
      ((2*Real.exp τ) • cache-guidingMeanFromDisplacement 1 z cache D τ) τ := by
  let D₀ : ℝ → E := fun _ => D 0
  have hm : guidingMeanFromDisplacement 1 z cache D =
      guidingMeanFromDisplacement 1 z cache D₀ := by
    funext t
    simp [guidingMeanFromDisplacement, lag, D₀]
  have hc : HasDerivAt D₀ 0 (lag 1 τ) := hasDerivAt_const _ _
  rw [hm]
  simpa only [forcing_one, one_smul] using guideMean_hasDerivAt 1 τ z cache D₀ 0 hc

theorem guideMean_cell_hasDerivAt {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (η τ : ℝ)
    (hm : m.time (i+1) ≠ m.time i) :
    let D := fun t => causalPoint m w z cache oracle i t-euler z cache t
    let vel := causalVelocity m w z cache oracle i (lag η τ)-Real.exp (lag η τ) • cache
    HasDerivAt (guidingMeanFromDisplacement η z cache D)
      (forcing η τ cache vel-η • guidingMeanFromDisplacement η z cache D τ) τ :=
  guideMean_hasDerivAt η τ z cache _ _
    ((hasDerivAt_causalPoint m w z cache oracle i _ hm).sub (hasDerivAt_euler z cache _))

end SqrtDiffusion.Corrector.November
