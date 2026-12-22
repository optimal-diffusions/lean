import SqrtDiffusion.CurrentMatching.Stopped.Agreement
import SqrtDiffusion.CurrentMatching.Stopped.FrozenTV

/-! Localization for the actual original weak-solution path laws, followed by
TV convergence of any locally agreeing approximations and their endpoints. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {h eta R : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {P : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

def weakPathLaw (_hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    Measure (VectorPath 0 h ι) := Q.map X

instance (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    IsProbabilityMeasure (weakPathLaw hsol) := by
  let : IsProbabilityMeasure Q:=hsol.brownian.probability
  exact (Measure.isProbabilityMeasure_map_iff hsol.measurable.aemeasurable).2 inferInstance

theorem weak_path_tv_le_two_exit (heta : 0<eta) (hR : 0<R)
    (hfm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hgm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hAgree : ∀ t : Icc (0:ℝ) h,∀ y : EuclideanSpace ℝ ι,‖y‖<R → f t y=g t y)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G P C Y) :
    SqrtDiffusion.totalVariationDistance (weakPathLaw hsolF) (weakPathLaw hsolG)≤
      2*(weakPathLaw hsolF).real {w | R≤‖w‖} :=
  tv_le_two_exit_of_frozen_eq hh hR _ _
    (weak_frozen_laws_eq_of_agree heta hR hfm hgm hf hg hAgree hsolF hsolG)

theorem tendsto_tv_of_local_frozen_eq (hh : 0≤h)
    (P : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P]
    (Q : ℕ → Measure (VectorPath 0 h ι)) [∀ n,IsProbabilityMeasure (Q n)]
    (hLaw : ∀ n : ℕ,P.map (physicalFreeze hh ((n:ℝ)+1))=
      (Q n).map (physicalFreeze hh ((n:ℝ)+1))) :
    Tendsto (fun n : ℕ => SqrtDiffusion.totalVariationDistance P (Q n)) atTop (𝓝 0) := by
  have H:= (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_spatial_tail hh P)
  simp only [ENNReal.toReal_zero] at H
  have H2 : Tendsto (fun n : ℕ => 2*P.real {w | (n:ℝ)+1≤‖w‖}) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,measureReal_def] using tendsto_const_nhds.mul H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H2
    (fun _n : ℕ => SqrtDiffusion.totalVariationDistance_nonneg _ _)
    (fun n => tv_le_two_exit_of_frozen_eq hh (by positivity) P (Q n) (hLaw n))

theorem tendsto_tv_map_of_local_frozen_eq {E : Type*} [MeasurableSpace E]
    (hh : 0≤h) (P : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P]
    (Q : ℕ → Measure (VectorPath 0 h ι)) [∀ n,IsProbabilityMeasure (Q n)]
    (hLaw : ∀ n : ℕ,P.map (physicalFreeze hh ((n:ℝ)+1))=
      (Q n).map (physicalFreeze hh ((n:ℝ)+1)))
    (e : VectorPath 0 h ι → E) (he : Measurable e) :
    Tendsto (fun n : ℕ => SqrtDiffusion.totalVariationDistance (P.map e) ((Q n).map e)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tv_of_local_frozen_eq hh P Q hLaw)
    (fun _n : ℕ => SqrtDiffusion.totalVariationDistance_nonneg _ _)
    (fun n : ℕ => SqrtDiffusion.totalVariationDistance_map_le P (Q n) e he)

end SqrtDiffusion.CurrentMatching.Stopped
