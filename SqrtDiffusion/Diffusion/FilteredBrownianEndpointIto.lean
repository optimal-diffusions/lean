import SqrtDiffusion.Diffusion.FilteredProgressiveApproximation
import SqrtDiffusion.Diffusion.BrownianEndpointIto

/-! Actual terminal L2 completion on an arbitrary filtered Brownian space.
Finite arrays and approximations are constructed from the bounded progressive
field; universality and uniqueness follow from the proved difference isometry. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- A literal finite bounded predictable description on the actual original
filtration. The bound belongs to the array, not to a universal chosen sequence. -/
structure FilteredBrownianFiniteArray
    (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)) where
  N : ℕ
  times : Fin (N+1) → Icc a b
  monotone_times : Monotone times
  coeff : Fin N → Ω → (EuclideanSpace ℝ ι)
  measurable_coeff : ∀ j, Measurable[F (times j.castSucc)] (coeff j)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_coeff_le : ∀ j omega, ‖coeff j omega‖ ≤ bound

namespace FilteredBrownianFiniteArray
variable (D : FilteredBrownianFiniteArray (ι := ι) F)

/-- The array's actual spacetime L2 class. -/
def fieldLp (Q : Measure Ω) [IsProbabilityMeasure Q] :
    Lp (EuclideanSpace ℝ ι) 2 ((volume.restrict (Icc a b)).prod Q) :=
  (MemLp.of_bound (measurable_filteredPredictableField D.times D.coeff D.measurable_coeff).aestronglyMeasurable
    D.bound (Filter.Eventually.of_forall fun p => norm_filteredPredictableField_le
      D.times D.monotone_times D.coeff D.bound D.bound_nonneg D.norm_coeff_le p.1 p.2)).toLp
    (fun p : ℝ × Ω => filteredPredictableField D.times D.coeff p.1 p.2)

/-- The actual finite stochastic endpoint L2 class under the original law. -/
def endpointLp (hB : IsFilteredBrownianPath hab F Q B) : Lp ℝ 2 Q :=
  (hB.memLp_finiteSum_two D.times D.coeff D.measurable_coeff D.bound D.bound_nonneg
    D.norm_coeff_le (Fin.last D.N)).toLp
    (filteredPredictableSum (B := B) D.times D.coeff (Fin.last D.N))

end FilteredBrownianFiniteArray

/-- Constant-one distance identity for any two bounded finite descriptions. -/
theorem filteredFiniteEndpoint_dist_eq_field_dist (hB : IsFilteredBrownianPath hab F Q B)
    [IsProbabilityMeasure Q] (D G : FilteredBrownianFiniteArray (ι := ι) F) :
    dist (D.endpointLp hB) (G.endpointLp hB) = dist (D.fieldLp Q) (G.fieldLp Q) := by
  let hd := hB.memLp_finiteSum_two D.times D.coeff D.measurable_coeff D.bound D.bound_nonneg
    D.norm_coeff_le (Fin.last D.N)
  let hg := hB.memLp_finiteSum_two G.times G.coeff G.measurable_coeff G.bound G.bound_nonneg
    G.norm_coeff_le (Fin.last G.N)
  let fd := hB.memLp_finiteField_two D.times D.monotone_times D.coeff D.measurable_coeff
    D.bound D.bound_nonneg D.norm_coeff_le
  let fg := hB.memLp_finiteField_two G.times G.monotone_times G.coeff G.measurable_coeff
    G.bound G.bound_nonneg G.norm_coeff_le
  have he := brownian_norm_sq_toLp Q (hd.sub hg)
  have hf := brownian_norm_sq_toLp _ (fd.sub fg)
  have hi := hB.integral_finiteSum_sub_sq D.times D.monotone_times D.coeff D.measurable_coeff
    D.bound D.bound_nonneg D.norm_coeff_le G.times G.monotone_times G.coeff G.measurable_coeff
    G.bound G.bound_nonneg G.norm_coeff_le
  simp only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] at he hf
  change ‖D.endpointLp hB-G.endpointLp hB‖^2 = _ at he
  change ‖D.fieldLp Q-G.fieldLp Q‖^2 = _ at hf
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [norm_nonneg (D.endpointLp hB-G.endpointLp hB),norm_nonneg (D.fieldLp Q-G.fieldLp Q)]

variable (F) (hab) (Q) [IsProbabilityMeasure Q]
variable (theta : Icc a b → Ω → (EuclideanSpace ℝ ι)) (htheta : IsProgressive F theta)
variable {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)

/-- The actual zero-extended bounded progressive field's spacetime L2 class. -/
def filteredProgressiveFieldLp
    (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)) (hab : a ≤ b)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (theta : Icc a b → Ω → (EuclideanSpace ℝ ι))
    (htheta : IsProgressive F theta) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t omega, ‖theta t omega‖ ≤ K) :
    Lp (EuclideanSpace ℝ ι) 2 ((volume.restrict (Icc a b)).prod Q) := by
  have hi : MemLp (fun p : ℝ × Ω => intervalZero theta p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod Q) :=
    MemLp.of_bound (measurable_intervalZero theta (measurable_process F hab theta htheta)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun p => intervalZero_norm_le theta hK hbound p.1 p.2)
  exact hi.toLp (fun p : ℝ × Ω => intervalZero theta p.1 p.2)
include htheta hK hbound in
/-- No finite-array sequence is supplied: it follows from actual generic
backward-average approximation on the original filtration and law. -/
theorem exists_filteredFiniteArray_tendsto :
    ∃ D : ℕ → FilteredBrownianFiniteArray (ι := ι) F,
      Tendsto (fun n => (D n).fieldLp Q) atTop
        (𝓝 (filteredProgressiveFieldLp F hab Q theta htheta hK hbound)) := by
  obtain ⟨N,times,coeff,hmono,_hfirst,_hlast,hmeas,hboundD,_hint,hconv⟩ :=
    exists_filteredPredictableApproximation (F := F) (hab := hab) (mu := Q) (theta := theta) (htheta := htheta) (hK := hK) (hbound := hbound)
  let D : ℕ → FilteredBrownianFiniteArray (ι := ι) F := fun n =>
    ⟨N n,times n,hmono n,coeff n,hmeas n,K,hK,hboundD n⟩
  refine ⟨D, ?_⟩
  have hf (n : ℕ) : MemLp (fun p : ℝ × Ω => filteredPredictableField (times n) (coeff n) p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod Q) :=
    MemLp.of_bound (measurable_filteredPredictableField (times n) (coeff n) (hmeas n)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun p => norm_filteredPredictableField_le
        (times n) (hmono n) (coeff n) K hK (hboundD n) p.1 p.2)
  have ht : MemLp (fun p : ℝ × Ω => intervalZero theta p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod Q) := MemLp.of_bound
    (measurable_intervalZero theta (measurable_process F hab theta htheta)).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => intervalZero_norm_le theta hK hbound p.1 p.2)
  exact brownian_tendsto_toLp_of_integral_sq _ hf ht hconv

include htheta hK hbound in
/-- Completion is independent of every actual bounded finite approximation,
not a hypothesis asserting a desired limit for one chosen sequence. -/
theorem existsUnique_filteredEndpointIto (hB : IsFilteredBrownianPath hab F Q B) :
    ∃! I : Lp ℝ 2 Q, ∀ D : ℕ → FilteredBrownianFiniteArray (ι := ι) F,
      Tendsto (fun n => (D n).fieldLp Q) atTop
        (𝓝 (filteredProgressiveFieldLp F hab Q theta htheta hK hbound)) →
      Tendsto (fun n => (D n).endpointLp hB) atTop (𝓝 I) := by
  obtain ⟨D,hD⟩ := exists_filteredFiniteArray_tendsto (F := F) (hab := hab) (Q := Q) (theta := theta) (htheta := htheta) (hK := hK) (hbound := hbound)
  have hc : CauchySeq (fun n => (D n).endpointLp hB) := by
    have hf := hD.cauchySeq
    rw [Metric.cauchySeq_iff] at hf ⊢
    simpa only [filteredFiniteEndpoint_dist_eq_field_dist] using hf
  obtain ⟨I,hI⟩ := cauchySeq_tendsto_of_complete hc
  have hall : ∀ G : ℕ → FilteredBrownianFiniteArray (ι := ι) F,
      Tendsto (fun n => (G n).fieldLp Q) atTop
        (𝓝 (filteredProgressiveFieldLp F hab Q theta htheta hK hbound)) →
      Tendsto (fun n => (G n).endpointLp hB) atTop (𝓝 I) := by
    intro G hG
    apply hI.congr_dist
    simpa only [filteredFiniteEndpoint_dist_eq_field_dist,dist_self] using hD.dist hG
  refine ⟨I,hall,?_⟩
  intro J hJ
  exact tendsto_nhds_unique (hJ D hD) hI

include htheta hK hbound in
/-- The terminal stochastic integral constructed on the actual filtered space. -/
def filteredEndpointIto (hB : IsFilteredBrownianPath hab F Q B) : Lp ℝ 2 Q :=
  Classical.choose (existsUnique_filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := theta) (htheta := htheta) (hK := hK) (hbound := hbound) hB)

/-- Every actual finite approximation converges to this same constructed
terminal integral. -/
theorem tendsto_filteredEndpointIto_of_fields (hB : IsFilteredBrownianPath hab F Q B)
    (D : ℕ → FilteredBrownianFiniteArray (ι := ι) F)
    (hD : Tendsto (fun n => (D n).fieldLp Q) atTop
      (𝓝 (filteredProgressiveFieldLp F hab Q theta htheta hK hbound))) :
    Tendsto (fun n => (D n).endpointLp hB) atTop
      (𝓝 (filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := theta) (htheta := htheta) (hK := hK) (hbound := hbound) hB)) :=
  (Classical.choose_spec (existsUnique_filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := theta) (htheta := htheta) (hK := hK) (hbound := hbound) hB)).1 D hD

end SqrtDiffusion.Diffusion
