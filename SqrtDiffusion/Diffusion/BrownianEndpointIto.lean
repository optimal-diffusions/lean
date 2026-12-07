import SqrtDiffusion.Diffusion.BrownianFiniteLpIsometry
import SqrtDiffusion.Diffusion.BrownianPredictableApproximation

/-! # Scalar terminal Ito completion for the actual bounded progressive class

The constructor invokes the proved finite-array approximation theorem. Every
valid array approximation has the same limit; the carrier and law never change.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

theorem brownian_dist_sq_toLp {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] (ν : Measure X) {f g : X → V}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, ‖f x-g x‖ ^ 2 ∂ν := by
  rw [dist_eq_norm]
  change ‖(hf.sub hg).toLp (f - g)‖ ^ 2 = _
  exact brownian_norm_sq_toLp ν (hf.sub hg)

theorem brownian_tendsto_toLp_of_integral_sq {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] (ν : Measure X) {f : ℕ → X → V} {g : X → V}
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (hc : Tendsto (fun n => ∫ x, ‖f n x-g x‖ ^ 2 ∂ν) atTop (𝓝 (0:ℝ))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hsq : Tendsto (fun n => dist ((hf n).toLp (f n)) (hg.toLp g) ^ 2)
      atTop (𝓝 (0:ℝ)) := by
    simpa only [brownian_dist_sq_toLp] using hc
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (dist_nonneg), Real.sqrt_zero] using hsqrt

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖theta t ω‖ ≤ K)

include htheta hK hbound in
theorem memLp_brownianProgressiveField_two :
    MemLp (fun p : ℝ × (H × VectorPath a b ι) => intervalZero theta p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
  MemLp.of_bound
    (measurable_intervalZero theta (measurable_process _ hab theta htheta)).aestronglyMeasurable K
    (Eventually.of_forall fun p => intervalZero_norm_le theta hK hbound p.1 p.2)

def brownianProgressiveFieldLp : Lp (EuclideanSpace ℝ ι) 2
    ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
  (memLp_brownianProgressiveField_two hab μ theta htheta hK hbound).toLp
    (fun p => intervalZero theta p.1 p.2)

/-- This existence statement uses actual constructed arrays, not a density premise. -/
theorem exists_brownianFiniteArray_tendsto :
    ∃ D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab,
      Tendsto (fun n => (D n).fieldLp μ) atTop
        (𝓝 (brownianProgressiveFieldLp hab μ theta htheta hK hbound)) := by
  obtain ⟨N,times,coeff,hmono,_hfirst,_hlast,hmeas,hboundD,_hint,hconv⟩ :=
    exists_brownianPredictableApproximation hab μ theta htheta hK hbound
  let D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab := fun n =>
    ⟨N n,times n,hmono n,coeff n,hmeas n,K,hK,hboundD n⟩
  refine ⟨D,?_⟩
  exact brownian_tendsto_toLp_of_integral_sq _
    (fun n => memLp_brownianPredictableField_two hab μ (times n) (hmono n)
      (coeff n) (hmeas n) K hK (hboundD n))
    (memLp_brownianProgressiveField_two hab μ theta htheta hK hbound) hconv

omit theta htheta hK hbound in
/-- Different actual grids, coefficients and per-array bounds have the same limit
whenever their spacetime L2 classes converge to the same target. -/
theorem tendsto_brownianEndpoint_of_common_field_limit
    (D F : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab)
    (x : Lp (EuclideanSpace ℝ ι) 2
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))))
    (I : Lp ℝ 2 (μ.prod (vectorPathLaw hab ι)))
    (hD : Tendsto (fun n => (D n).fieldLp μ) atTop (𝓝 x))
    (hF : Tendsto (fun n => (F n).fieldLp μ) atTop (𝓝 x))
    (hI : Tendsto (fun n => (D n).endpointLp μ) atTop (𝓝 I)) :
    Tendsto (fun n => (F n).endpointLp μ) atTop (𝓝 I) := by
  apply hI.congr_dist
  simpa only [brownianFiniteEndpoint_dist_eq_field_dist, dist_self] using hD.dist hF

/-- Existence and uniqueness against every actual finite-array approximation. -/
theorem exists_brownianEndpointIto :
    ∃ I : Lp ℝ 2 (μ.prod (vectorPathLaw hab ι)),
      ∀ D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab,
        Tendsto (fun n => (D n).fieldLp μ) atTop
          (𝓝 (brownianProgressiveFieldLp hab μ theta htheta hK hbound)) →
        Tendsto (fun n => (D n).endpointLp μ) atTop (𝓝 I) := by
  obtain ⟨D,hD⟩ := exists_brownianFiniteArray_tendsto hab μ theta htheta hK hbound
  obtain ⟨I,hI⟩ := exists_brownianFiniteEndpoint_limit hab μ D hD.cauchySeq
  exact ⟨I,fun F hF => tendsto_brownianEndpoint_of_common_field_limit hab μ D F _ I hD hF hI⟩

def brownianEndpointIto : Lp ℝ 2 (μ.prod (vectorPathLaw hab ι)) :=
  Classical.choose (exists_brownianEndpointIto hab μ theta htheta hK hbound)

theorem tendsto_brownianEndpointIto_of_fields
    (D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab)
    (hD : Tendsto (fun n => (D n).fieldLp μ) atTop
      (𝓝 (brownianProgressiveFieldLp hab μ theta htheta hK hbound))) :
    Tendsto (fun n => (D n).endpointLp μ) atTop
      (𝓝 (brownianEndpointIto hab μ theta htheta hK hbound)) :=
  Classical.choose_spec (exists_brownianEndpointIto hab μ theta htheta hK hbound) D hD

end SqrtDiffusion.Diffusion
