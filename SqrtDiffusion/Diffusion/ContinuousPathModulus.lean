import SqrtDiffusion.Diffusion.BrownianPathMoments
import Mathlib.Topology.ContinuousMap.Algebra

/-! # A compact-pair modulus for actual continuous paths

The modulus is the norm of a genuine continuous map on the compact set of
pairs at the prescribed time distance. No arbitrary real supremum is used.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" => Brownian.VectorPath a b ι

/-- The original compact time-pair carrier, including the diagonal at width zero. -/
abbrev PathModulusPair (a b delta : ℝ) := {p : Icc a b × Icc a b // |p.1.val-p.2.val| ≤ delta}

instance (delta : ℝ) : CompactSpace (PathModulusPair a b delta) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).abs continuous_const).isCompact

theorem pathModulusPair_nonempty (hab : a ≤ b) {delta : ℝ} (hd : 0 ≤ delta) :
    Nonempty (PathModulusPair a b delta) :=
  ⟨⟨(⟨a,le_rfl,hab⟩,⟨a,le_rfl,hab⟩),by simpa only [sub_self,abs_zero] using hd⟩⟩

/-- Actual path differences on the compact pair carrier. -/
def pathPairDifference (delta : ℝ) (B : Path) : C(PathModulusPair a b delta,E) :=
  ⟨fun p => B p.val.1-B p.val.2,
    (B.continuous.comp (continuous_fst.comp continuous_subtype_val)).sub
      (B.continuous.comp (continuous_snd.comp continuous_subtype_val))⟩

/-- This scalar is finite, and bounds every increment at the prescribed width. -/
def continuousPathModulus (delta : ℝ) (B : Path) : ℝ := ‖pathPairDifference delta B‖

theorem continuous_pathPairDifference (delta : ℝ) : Continuous (pathPairDifference (ι := ι) (a := a) (b := b) delta) := by
  let fstMap : C(PathModulusPair a b delta,Icc a b) :=
    ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩
  let sndMap : C(PathModulusPair a b delta,Icc a b) :=
    ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩
  exact ((ContinuousMap.compCLM (R := ℝ) E fstMap).continuous.sub
    (ContinuousMap.compCLM (R := ℝ) E sndMap).continuous)

theorem continuous_continuousPathModulus (delta : ℝ) :
    Continuous (continuousPathModulus (ι := ι) (a := a) (b := b) delta) :=
  (continuous_pathPairDifference delta).norm

theorem continuousPathModulus_nonneg (delta : ℝ) (B : Path) : 0 ≤ continuousPathModulus delta B := norm_nonneg _

theorem continuousPathModulus_le (delta : ℝ) (B : Path) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ s t : Icc a b, |s.val-t.val| ≤ delta → ‖B s-B t‖ ≤ A) :
    continuousPathModulus delta B ≤ A := by
  apply (ContinuousMap.norm_le _ hA).mpr
  intro p
  exact hbound p.val.1 p.val.2 p.property

theorem norm_sub_le_continuousPathModulus (delta : ℝ) (B : Path) (s t : Icc a b)
    (hst : |s.val-t.val| ≤ delta) : ‖B s-B t‖ ≤ continuousPathModulus delta B :=
  (pathPairDifference delta B).norm_coe_le_norm ⟨(s,t),hst⟩

theorem continuousPathModulus_le_two_norm (delta : ℝ) (B : Path) :
    continuousPathModulus delta B ≤ 2*‖B‖ := by
  apply continuousPathModulus_le delta B (by positivity)
  intro s t _
  exact (norm_sub_le _ _).trans (by linarith [B.norm_coe_le_norm s,B.norm_coe_le_norm t])

@[simp] theorem continuousPathModulus_zero_width (B : Path) : continuousPathModulus 0 B = 0 := by
  apply le_antisymm _ (continuousPathModulus_nonneg _ _)
  apply continuousPathModulus_le 0 B le_rfl
  intro s t hst
  have he : s = t := Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hst))
  simp only [he,sub_self,norm_zero,le_refl]

theorem integrable_continuousPathModulus (P : Measure Path)
    (hnorm : Integrable (fun B : Path => ‖B‖) P) (delta : ℝ) :
    Integrable (continuousPathModulus delta) P := by
  apply (hnorm.const_mul 2).mono' (continuous_continuousPathModulus delta).measurable.aestronglyMeasurable
  exact ae_of_all _ (fun B => by
    rw [Real.norm_eq_abs,abs_of_nonneg (continuousPathModulus_nonneg _ _)]
    exact continuousPathModulus_le_two_norm _ _)

/-- The functional is genuinely 2-Lipschitz, independently of the time width. -/
theorem abs_continuousPathModulus_sub_le (delta : ℝ) (B C : Path) :
    |continuousPathModulus delta B-continuousPathModulus delta C| ≤ 2*‖B-C‖ := by
  have he : pathPairDifference delta B-pathPairDifference delta C = pathPairDifference delta (B-C) := by
    apply ContinuousMap.ext
    intro p
    change (B p.val.1-B p.val.2)-(C p.val.1-C p.val.2) =
      (B p.val.1-C p.val.1)-(B p.val.2-C p.val.2)
    abel
  exact (abs_norm_sub_norm_le _ _).trans (by rw [he]; exact continuousPathModulus_le_two_norm delta (B-C))

/-- Uniform continuity on the actual compact interval makes the full pair modulus vanish. -/
theorem tendsto_continuousPathModulus {delta : ℕ → ℝ} (hdelta : Tendsto delta atTop (𝓝 0))
    (B : Path) : Tendsto (fun n => continuousPathModulus (delta n) B) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro epsilon hepsilon
  have hu : UniformContinuous B := CompactSpace.uniformContinuous_of_continuous B.continuous
  obtain ⟨d,hd,hbound⟩ := (Metric.uniformContinuous_iff_le (f := fun t : Icc a b => B t)).mp hu
    (epsilon/2) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hdelta d hd
  refine ⟨N,?_⟩
  intro n hn
  have hw : delta n ≤ d := by
    have hh := hN n hn
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans hh.le
  have hm : continuousPathModulus (delta n) B ≤ epsilon/2 := by
    apply continuousPathModulus_le _ _ (by positivity)
    intro s t hst
    have hh : dist s t ≤ d := by exact hst.trans hw
    simpa only [dist_eq_norm] using hbound hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (continuousPathModulus_nonneg _ _)]
  linarith

/-- Bounded domination proves a genuine first-moment limit under a fixed path law. -/
theorem tendsto_integral_continuousPathModulus (P : Measure Path)
    (hnorm : Integrable (fun B : Path => ‖B‖) P) {delta : ℕ → ℝ}
    (hdelta : Tendsto delta atTop (𝓝 0)) :
    Tendsto (fun n => ∫ B, continuousPathModulus (delta n) B ∂P) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (fun B : Path => 2*‖B‖)
    (fun n => (continuous_continuousPathModulus (delta n)).measurable.aestronglyMeasurable)
    (hnorm.const_mul 2)
    (fun n => ae_of_all P (fun B => by
      rw [Real.norm_eq_abs,abs_of_nonneg (continuousPathModulus_nonneg _ _)]
      exact continuousPathModulus_le_two_norm _ _))
    (ae_of_all P (fun B => tendsto_continuousPathModulus hdelta B))
  simpa only [integral_zero] using hh

/-- The actual Brownian law supplies its own genuine integrable path norm. -/
theorem tendsto_integral_brownianPathModulus (hab : a ≤ b) {delta : ℕ → ℝ}
    (hdelta : Tendsto delta atTop (𝓝 0)) :
    Tendsto (fun n => ∫ B : Path, continuousPathModulus (delta n) B ∂Brownian.vectorPathLaw hab ι)
      atTop (𝓝 0) :=
  tendsto_integral_continuousPathModulus _
    ((Brownian.memLp_vectorPath_two (ι := ι) hab).integrable (by norm_num)).norm hdelta

/-- Markov under the genuine fixed law turns the first-moment limit into strict-tail convergence. -/
theorem tendsto_measureReal_continuousPathModulus (P : Measure Path) [IsFiniteMeasure P]
    (hnorm : Integrable (fun B : Path => ‖B‖) P) {delta : ℕ → ℝ}
    (hdelta : Tendsto delta atTop (𝓝 0)) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun n => P.real {B | epsilon < continuousPathModulus (delta n) B}) atTop (𝓝 0) := by
  have hl := (tendsto_integral_continuousPathModulus P hnorm hdelta).div_const epsilon
  simp only [zero_div] at hl
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hl
  intro n
  apply (le_div_iff₀ hepsilon).mpr
  rw [mul_comm]
  have hm : P.real {B | epsilon < continuousPathModulus (delta n) B} ≤
      P.real {B | epsilon ≤ continuousPathModulus (delta n) B} :=
    measureReal_mono (fun B hB => show epsilon ≤ continuousPathModulus (delta n) B from
      (show epsilon < continuousPathModulus (delta n) B from hB).le)
  apply (mul_le_mul_of_nonneg_left hm hepsilon.le).trans
  exact mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (continuousPathModulus_nonneg (delta n)))
    (integrable_continuousPathModulus P hnorm (delta n)) epsilon

end SqrtDiffusion.Diffusion
