import SqrtDiffusion.Diffusion.BrownianFiniteRefinement
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Actual finite predictable arrays as spacetime and terminal L2 classes -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

/-- A literal finite description, with its genuine raw-prefix predictability and
finite pointwise bound. Partial grids and repeated nodes are permitted. -/
structure BrownianFiniteArray (hab : a ≤ b) where
  N : ℕ
  times : Fin (N + 1) → Icc a b
  monotone_times : Monotone times
  coeff : Fin N → H × VectorPath a b ι → EuclideanSpace ℝ ι
  measurable_coeff : ∀ j,
    Measurable[brownianHistoryFiltration hab (times j.castSucc)] (coeff j)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_coeff_le : ∀ j ω, ‖coeff j ω‖ ≤ bound

namespace BrownianFiniteArray
variable {hab : a ≤ b} (D : BrownianFiniteArray (H := H) (ι := ι) hab)
variable (μ : Measure H) [IsProbabilityMeasure μ]

def fieldLp : Lp (EuclideanSpace ℝ ι) 2
    ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
  (memLp_brownianPredictableField_two hab μ D.times D.monotone_times D.coeff
    D.measurable_coeff D.bound D.bound_nonneg D.norm_coeff_le).toLp
      (fun z => brownianPredictableField D.times D.coeff z.1 z.2)

def endpointLp : Lp ℝ 2 (μ.prod (vectorPathLaw hab ι)) :=
  (memLp_brownianPredictableSum_two hab μ D.times D.coeff D.measurable_coeff
    D.bound D.bound_nonneg D.norm_coeff_le (Fin.last D.N)).toLp
      (brownianPredictableSum D.times D.coeff (Fin.last D.N))

end BrownianFiniteArray

/-- Standard L2 inner-product identity, with a.e. representative replacement. -/
theorem brownian_norm_sq_toLp {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] (ν : Measure X) {f : X → V} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem brownianFiniteEndpoint_dist_eq_field_dist
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (D F : BrownianFiniteArray (H := H) (ι := ι) hab) :
    dist (D.endpointLp μ) (F.endpointLp μ) = dist (D.fieldLp μ) (F.fieldLp μ) := by
  let hd := memLp_brownianPredictableSum_two hab μ D.times D.coeff D.measurable_coeff
    D.bound D.bound_nonneg D.norm_coeff_le (Fin.last D.N)
  let hf := memLp_brownianPredictableSum_two hab μ F.times F.coeff F.measurable_coeff
    F.bound F.bound_nonneg F.norm_coeff_le (Fin.last F.N)
  let gd := memLp_brownianPredictableField_two hab μ D.times D.monotone_times D.coeff
    D.measurable_coeff D.bound D.bound_nonneg D.norm_coeff_le
  let gf := memLp_brownianPredictableField_two hab μ F.times F.monotone_times F.coeff
    F.measurable_coeff F.bound F.bound_nonneg F.norm_coeff_le
  have he := brownian_norm_sq_toLp _ (hd.sub hf)
  have hg := brownian_norm_sq_toLp _ (gd.sub gf)
  have hi := integral_brownianPredictableSum_sub_sq hab μ
    D.times D.monotone_times D.coeff D.measurable_coeff D.bound D.bound_nonneg D.norm_coeff_le
    F.times F.monotone_times F.coeff F.measurable_coeff F.bound F.bound_nonneg F.norm_coeff_le
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at he hg
  change ‖D.endpointLp μ - F.endpointLp μ‖ ^ 2 = _ at he
  change ‖D.fieldLp μ - F.fieldLp μ‖ ^ 2 = _ at hg
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (D.endpointLp μ - F.endpointLp μ),
    norm_nonneg (D.fieldLp μ - F.fieldLp μ)]

theorem cauchySeq_brownianFiniteEndpoint
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab)
    (hc : CauchySeq (fun n => (D n).fieldLp μ)) :
    CauchySeq (fun n => (D n).endpointLp μ) := by
  rw [Metric.cauchySeq_iff] at hc ⊢
  simpa only [brownianFiniteEndpoint_dist_eq_field_dist] using hc

/-- Completion uses the scalar L2 space on the same full labelled path law. -/
theorem exists_brownianFiniteEndpoint_limit
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab)
    (hc : CauchySeq (fun n => (D n).fieldLp μ)) :
    ∃ I : Lp ℝ 2 (μ.prod (vectorPathLaw hab ι)),
      Tendsto (fun n => (D n).endpointLp μ) atTop (𝓝 I) :=
  cauchySeq_tendsto_of_complete (cauchySeq_brownianFiniteEndpoint hab μ D hc)

end SqrtDiffusion.Diffusion
