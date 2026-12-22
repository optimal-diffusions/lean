import SqrtDiffusion.CurrentUpper.GuideFundamental
import SqrtDiffusion.Corrector.NovemberGaussianQueryLaw

/-! Genuine filtered Gaussian reference dynamics for the general AC guide,
including the initial Dirac law and eta=1. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle

theorem continuous_boundedGuideMean {d : ℕ} (eta : ℝ) (z cache : E d)
    (v : ℝ → E d) (hi : Integrable v volume) :
    Continuous (boundedGuideMean eta z cache v) := by
  have hp : Continuous (fun t : ℝ => ∫ u in (0:ℝ)..t,v u):=
    intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0
  unfold boundedGuideMean guidingMeanFromDisplacement gaussianReferenceMean guideDisplacement lag
  fun_prop

def boundedGuidePath {d : ℕ} (h eta : ℝ) (z cache : E d) (v : ℝ → E d)
    (hi : Integrable v volume) : VectorPath 0 h (Fin d) :=
  ⟨fun t => boundedGuideMean eta z cache v t,
    (continuous_boundedGuideMean eta z cache v hi).comp continuous_subtype_val⟩

theorem boundedGuidePath_weak {d : ℕ} {h M eta : ℝ} (hh : 0≤h) (heta : 0≤eta)
    (hM : 0≤M) (z cache : E d) (v : ℝ → E d) (hi : Integrable v volume)
    (hb : ∀ t,‖v t‖≤M) :
    IsWeakAdditiveSolution hh eta z (fun t y => boundedGuideForce eta cache v t-eta • y)
      (brownianHistoryFiltration hh) ((Measure.dirac ()).prod (vectorPathLaw hh (Fin d)))
      Prod.snd (affineReference hh heta (boundedGuidePath h eta z cache v hi)) := by
  let mean:=boundedGuidePath h eta z cache v hi
  have hfund:=boundedGuideMean_fundamental hh hM eta z cache v hi hb
  have he (t : ℝ) (ht : t∈Icc (0:ℝ) h) :
      forcingExtension hh mean t=boundedGuideMean eta z cache v t := by
    rw [forcingExtension_of_mem hh mean ht]
    rfl
  have hir : IntervalIntegrable (fun t => boundedGuideForce eta cache v t-
      eta • forcingExtension hh mean t) volume 0 h := by
    apply hfund.1.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    filter_upwards [] with t ht
    rw [uIoc_of_le hh] at ht
    rw [he t ⟨ht.1.le,ht.2⟩]
  apply affineReference_weak hh heta z mean (boundedGuideForce eta cache v) hir
  intro t
  change boundedGuideMean eta z cache v t=z+_
  rw [hfund.2 t t.property]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.property.1] at hu
  dsimp only
  rw [he u ⟨hu.1,hu.2.trans t.property.2⟩]

theorem boundedGuidePath_query_marginal {d : ℕ} {h eta : ℝ} (hh : 0≤h) (heta : 0≤eta)
    (z cache : E d) (v : ℝ → E d) (hi : Integrable v volume) (t : Icc (0:ℝ) h) :
    ((Measure.dirac ()).prod (vectorPathLaw hh (Fin d))).map
      (fun w => affineReference hh heta (boundedGuidePath h eta z cache v hi) w t)=
      (stdGaussian (E d)).map (fun g => estimateQuery (referenceTilt eta t.val)
        (z+∫ u in (0:ℝ)..lag eta t.val,v u) (Real.exp (lag eta t.val) • cache) g) := by
  have H:=affineReference_query_marginal hh heta (boundedGuidePath h eta z cache v hi)
    t z cache (guideDisplacement cache v (lag eta t.val)) rfl
  dsimp only at H
  convert H using 1
  congr 1
  funext g
  congr 1
  unfold guideDisplacement
  abel

end SqrtDiffusion.CurrentUpper
