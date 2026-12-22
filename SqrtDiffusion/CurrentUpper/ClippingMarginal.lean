import SqrtDiffusion.CurrentUpper.ClippingPathOverflow

/-! The drift norm along the actual reference path inherits the already
proved actual marginal Lp bound. No new probability or integrability gate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {h : ℝ}
local notation "E" => EuclideanSpace ℝ ι

theorem clipping_path_norm_of_marginal (μ : Measure Ω) (X : Ω → VectorPath 0 h ι)
    (hX : Measurable X) (g : ℝ → E → E)
    (hg : Measurable (fun q : Icc (0:ℝ) h × E => g q.1 q.2)) (t : Icc (0:ℝ) h)
    {p : ℝ≥0∞} {B : ℝ}
    (hLp : MemLp (g t) p (μ.map (fun w => X w t)))
    (hb : lpNorm (g t) p (μ.map (fun w => X w t))≤B) :
    MemLp (clippingPathNorm g t.val) p (μ.map X) ∧
      lpNorm (clippingPathNorm g t.val) p (μ.map X)≤B := by
  let ev : VectorPath 0 h ι → E:=fun w => w t
  have hev : Measurable ev:=ContinuousMap.measurable_eval t
  have hgm : Measurable (g t):=hg.comp (measurable_const.prodMk measurable_id)
  have hlaw : (μ.map X).map ev=μ.map (fun w => X w t):=Measure.map_map hev hX
  have hLpm : MemLp (g t ∘ ev) p (μ.map X) := by
    apply MemLp.comp_of_map (f:=ev) _ hev.aemeasurable
    rw [hlaw]
    exact hLp
  have hfn : clippingPathNorm g t.val=(fun w => ‖(g t ∘ ev) w‖) := by
    funext w
    unfold clippingPathNorm intervalZero
    rw [dite_eq_left t.property]
    rfl
  rw [hfn]
  refine ⟨hLpm.norm,?_⟩
  rw [lpNorm_norm hLpm.aestronglyMeasurable]
  have he : lpNorm (g t) p ((μ.map X).map ev)=lpNorm (g t ∘ ev) p (μ.map X) := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_map_measure hgm.aestronglyMeasurable hev.aemeasurable]
  rw [← he,hlaw]
  exact hb

theorem clipping_path_norm_ae (μ : Measure Ω) (X : Ω → VectorPath 0 h ι)
    (hX : Measurable X) (g : ℝ → E → E)
    (hg : Measurable (fun q : Icc (0:ℝ) h × E => g q.1 q.2))
    {p : ℝ≥0∞} {B : ℝ}
    (hLp : ∀ᵐ u : ℝ,∀ ht : u∈Ioc (0:ℝ) h,
      let t : Icc (0:ℝ) h:=⟨u,ht.1.le,ht.2⟩
      MemLp (g u) p (μ.map (fun w => X w t)) ∧
        lpNorm (g u) p (μ.map (fun w => X w t))≤B) :
    ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) h),MemLp (clippingPathNorm g u) p (μ.map X) ∧
      lpNorm (clippingPathNorm g u) p (μ.map X)≤B := by
  have hne : ∀ᵐ u : ℝ ∂volume,u≠0:=by simp [ae_iff]
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hLp,hne] with u hu hne huI
  have ht : u∈Ioc (0:ℝ) h:=⟨lt_of_le_of_ne huI.1 (Ne.symm hne),huI.2⟩
  exact clipping_path_norm_of_marginal μ X hX g hg ⟨u,huI⟩ (hu ht).1 (hu ht).2

end SqrtDiffusion.CurrentUpper
