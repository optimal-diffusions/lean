import SqrtDiffusion.CurrentMatching.Stopped.Localization

/-! Weak uniqueness follows from physical-ball localization and finite sup norms
of the original continuous paths. It needs no global growth bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.CurrentMatching.Stopped
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {P : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

theorem weak_path_law_unique (heta : 0<eta)
    (hfm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hf : IsLocallyBoundedDrift h f)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x f G P C Y) :
    Q.map X=P.map Y := by
  have hLaw : ∀ n : ℕ,(weakPathLaw hsolF).map (physicalFreeze hh ((n:ℝ)+1))=
      (weakPathLaw hsolG).map (physicalFreeze hh ((n:ℝ)+1)):=fun n =>
    weak_frozen_laws_eq_of_agree heta (by positivity) hfm hfm hf hf (fun _ _ _ => rfl) hsolF hsolG
  have H:=tendsto_tv_of_local_frozen_eq hh (weakPathLaw hsolF) (fun _ : ℕ => weakPathLaw hsolG) hLaw
  have hZero : SqrtDiffusion.totalVariationDistance (weakPathLaw hsolF) (weakPathLaw hsolG)=0:=
    tendsto_nhds_unique tendsto_const_nhds H
  have hEq : weakPathLaw hsolF=weakPathLaw hsolG := by
    apply Measure.ext
    intro A hA
    have hDiff:=SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance
      (weakPathLaw hsolF) (weakPathLaw hsolG) A hA
    rw [hZero] at hDiff
    have hReal : (weakPathLaw hsolF).real A=(weakPathLaw hsolG).real A:=
      sub_eq_zero.mp (abs_nonpos_iff.mp hDiff)
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hReal
  exact hEq

end SqrtDiffusion.CurrentMatching.Auxiliary
