import SqrtDiffusion.CurrentMatching.Auxiliary.Uniqueness

/-! Pointwise endpoint identification is independent of the original carrier or
filtration. No null set in label space is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {P : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

theorem weak_endpoint_law_unique (heta : 0<eta)
    (hfm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hf : IsLocallyBoundedDrift h f)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x f G P C Y) :
    Q.map (fun omega => X omega ⟨h,hh,le_rfl⟩)=
      P.map (fun omega => Y omega ⟨h,hh,le_rfl⟩) := by
  have H:=congrArg (fun μ : Measure (VectorPath 0 h ι) =>
      μ.map (fun w => w ⟨h,hh,le_rfl⟩)) (weak_path_law_unique heta hfm hf hsolF hsolG)
  simpa only [Measure.map_map (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable hsolF.measurable,
    Measure.map_map (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable hsolG.measurable,Function.comp_def] using H

theorem endpoint_law_identifies_any_weak (heta : 0<eta)
    (hfm : Measurable (fun p : Icc (0:ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hf : IsLocallyBoundedDrift h f)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x f G P C Y)
    (mu : Measure (EuclideanSpace ℝ ι))
    (hmu : mu=Q.map (fun omega => X omega ⟨h,hh,le_rfl⟩)) :
    mu=P.map (fun omega => Y omega ⟨h,hh,le_rfl⟩) :=
  hmu.trans (weak_endpoint_law_unique heta hfm hf hsolF hsolG)

end SqrtDiffusion.CurrentMatching.Auxiliary
