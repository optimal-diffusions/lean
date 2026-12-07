import SqrtDiffusion.November.LatentSteinBounds

open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology NNReal ContDiff
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem compact_multiplier_integrable {Y V : Type*} [MeasurableSpace Y]
    [TopologicalSpace V] [MeasurableSpace V] (P : Measure Y) [IsProbabilityMeasure P]
    (μ : Measure V) [SFinite μ] (a : V → ℝ) (g : Y × V → ℝ)
    (sa : HasCompactSupport a) (ma : Measurable a) (ia : Integrable a μ) (mg : Measurable g)
    (bound : ∀ s : Set V, IsCompact s → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ s, ∀ y, ‖g (y,z)‖ ≤ M) :
    Integrable (fun p : Y × V ↦ a p.2*g p) (P.prod μ) := by
  obtain ⟨M,hM,hb⟩ := bound _ sa
  have hi := (integrable_const (μ := P) M).mul_prod ia.norm
  apply hi.mono' ((ma.comp measurable_snd).mul mg).aestronglyMeasurable
  filter_upwards with p
  change ‖a p.2*g p‖ ≤ M*‖a p.2‖
  rw [norm_mul]
  by_cases h : p.2 ∈ tsupport a
  · exact (mul_le_mul_of_nonneg_left (hb _ h _) (norm_nonneg _)).trans_eq (mul_comm ..)
  · simp [image_eq_zero_of_notMem_tsupport h]

/-- Joint measurability of the true Gaussian flux and its coordinate
derivative, allowing tests on both the latent variable and the observation. -/
theorem latentSteinFlux_joint_continuous (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (e : E) :
    Continuous (fun p : E × E ↦ latentSteinFlux prior u e p.1 p.2) ∧
    Continuous (fun p : E × E ↦ fderiv ℝ (latentSteinFlux prior u e p.1) p.2 e) := by
  let C := posteriorCovariance prior u
  let H := fun z ↦ operatorTrace (C z)
  have cm : Continuous (posteriorMean prior u) :=
    (contDiff_posteriorMean_joint prior).continuous.comp (continuous_const.prodMk continuous_id)
  have cc := contDiff_spatial_covariance prior h₂ u
  have hH : ContDiff ℝ 1 H := operatorTrace.contDiff.comp (cc.of_le (by simp))
  have hU : Continuous (fun p : E × E ↦ posteriorFluctuation prior u p.2 p.1) :=
    (continuous_const (y := exp u) |>.smul continuous_fst).sub (cm.comp continuous_snd)
  have hr : Continuous (fun p : E × E ↦ p.2-posteriorMean prior u p.2) := continuous_snd.sub (cm.comp continuous_snd)
  have hζ : Continuous (fun p : E × E ↦ posteriorTimeScore prior u p.2 p.1) :=
    (hr.inner hU).sub ((hU.norm.pow 2).sub (hH.continuous.comp continuous_snd))
  have hk : Continuous (fun p : E × E ↦ quadraticWeight (exp u) p.2 p.1) := by unfold quadraticWeight; fun_prop
  refine ⟨(hk.mul (continuous_const.inner hU)).mul hζ,?_⟩
  simp_rw [latentSteinFlux_derivative prior h₂ u]
  have hC : Continuous (fun p : E × E ↦ C p.2 e) :=
    (cc.continuous.clm_apply continuous_const).comp continuous_snd
  have hD : Continuous (fun p : E × E ↦ fderiv ℝ H p.2 e) :=
    ((hH.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd
  exact hk.mul (((((hr.sub hU).inner continuous_const).neg.mul (continuous_const.inner hU)).mul hζ |>.sub
    ((continuous_const.inner hC).mul hζ)).add ((continuous_const.inner hU).mul
    ((((continuous_const.inner hU).add (hC.inner hU)).sub (hr.inner hC)).add hD)))

/-- Both local Fubini tests for a compact spatial cutoff follow from Gaussian
damping and the finite second moment. -/
theorem gaussian_stein_local_integrability (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u : ℝ) (v : E) (W χ : E → ℝ) {L : ℝ≥0}
    (hW : LipschitzWith L W) (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) :
    let Z := latentSteinFlux prior u v
    Integrable (fun p : E × E ↦ χ p.2*(lineDeriv ℝ W p.2 v*Z p.1 p.2+
      W p.2*fderiv ℝ (Z p.1) p.2 v)) (prior.prod volume) ∧
    Integrable (fun p : E × E ↦ fderiv ℝ χ p.2 v*(W p.2*Z p.1 p.2)) (prior.prod volume) := by
  intro Z
  have c := latentSteinFlux_joint_continuous prior h₂ u v
  let cut1 := fun z ↦ χ z*lineDeriv ℝ W z v
  let cut2 := fun z ↦ χ z*W z
  let cut3 := fun z ↦ fderiv ℝ χ z v*W z
  have cd : Continuous (fun z ↦ fderiv ℝ χ z v) := (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have m1 : Measurable cut1 := hχ.continuous.measurable.mul (measurable_lineDeriv (𝕜 := ℝ) (v := v) hW.continuous)
  have i1 : Integrable cut1 := (hχ.continuous.integrable_of_hasCompactSupport hs).mul_of_top_left (hW.memLp_lineDeriv v)
  have c2 : Continuous cut2 := hχ.continuous.mul hW.continuous
  have c3 : Continuous cut3 := cd.mul hW.continuous
  have s3 : HasCompactSupport cut3 := (hs.fderiv_apply ℝ v).mul_right
  have bd (s : Set E) (h : IsCompact s) := latentSteinFlux_compact_bound prior h₂ u v s h
  have bz (s : Set E) (h : IsCompact s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ s, ∀ x, ‖Z x z‖ ≤ M := by
    obtain ⟨M,a,b⟩ := bd s h; exact ⟨M,a,fun z hz x ↦ (b z hz x).1⟩
  have bd' (s : Set E) (h : IsCompact s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ s, ∀ x, ‖fderiv ℝ (Z x) z v‖ ≤ M := by
    obtain ⟨M,a,b⟩ := bd s h; exact ⟨M,a,fun z hz x ↦ (b z hz x).2⟩
  have l := compact_multiplier_integrable prior volume cut1 _ hs.mul_right m1 i1 c.1.measurable bz
  have m := compact_multiplier_integrable prior volume cut2 _ hs.mul_right c2.measurable
    (c2.integrable_of_hasCompactSupport hs.mul_right) c.2.measurable bd'
  have r := compact_multiplier_integrable prior volume cut3 _ s3 c3.measurable
    (c3.integrable_of_hasCompactSupport s3) c.1.measurable bz
  constructor
  · apply (l.add m).congr
    filter_upwards with p
    dsimp [cut1,cut2,Z]; ring
  · apply r.congr
    filter_upwards with p
    dsimp [cut3,Z]; ring

end SqrtDiffusion.November
