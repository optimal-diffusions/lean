import DiffusionLower.Revision20261203.PreprocessingWrappedOracleBorel
import DiffusionLower.Revision20261203.PreprocessingWrappedBundleProduct

/-! Measurable private book bundles and exact observed-data distribution
for arbitrary physical clean/noisy row assignments. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2800000
variable {r m k N : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

abbrev WrappedActualBundle (r m N : ℕ) (n : Fin k → ℕ) :=
  WrappedPrivateBook m n × (Fin N → Euc (r+m))

def wrappedPrivateActualGate (c : I → Euc r) (n : Fin k → ℕ) (i : I)
    (p : WrappedPrivateBook m n) (y : Euc r) :=
  wrappedCloudActivation (p.2.1-wrappedLabelConeMaximum c i y)

omit [Nonempty I] in
theorem wrappedPrivateActualGate_measurable (c : I → Euc r) (n : Fin k → ℕ) (i : I) :
    Measurable (wrappedPrivateActualGate (m:=m) c n i).uncurry :=
  wrappedCloudActivation_properties.1.comp
    (((wrappedPrivateThreshold_measurable (m:=m) n).comp measurable_fst).sub
      ((gaussianHardMaximum_continuous _ _).measurable.comp measurable_snd))

def wrappedPrivateActualCloud (n : Fin k → ℕ) (ell v : ℝ) (p : WrappedPrivateBook m n) :
    Measure (Euc m) := periodicPayload (wrappedPhaseCloud p.2.2) ell v

def wrappedPrivateActualRows (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : Fin N → TrainingKind) (t : Fin N → ℝ)
    (i : I) : Kernel (WrappedPrivateBook m n) (Fin N → Euc (r+m)) :=
  let cloud := wrappedPrivateActualCloud (m:=m) n ell v
  let _ (p : WrappedPrivateBook m n) : IsProbabilityMeasure (cloud p) :=
    wrapped_cloud_probability hl hv (hn p.1) p.2.2
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  wrappedPhysicalBookRowsKernel kind t (c i) (wrappedPrivateActualGate c n i)
    (wrappedPrivateActualGate_measurable c n i) (fun _ _ => wrappedCloudActivation_properties.2.2.2.1 _)
    cloud (wrappedPrivateCloud_measurable n ell v) base

instance wrappedPrivateActualRows_markov (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : Fin N → TrainingKind) (t : Fin N → ℝ) (i : I) :
    IsMarkovKernel (wrappedPrivateActualRows (m:=m) c n hn hl hv kind t i) := by
  let cloud := wrappedPrivateActualCloud (m:=m) n ell v
  let _ (p : WrappedPrivateBook m n) : IsProbabilityMeasure (cloud p) :=
    wrapped_cloud_probability hl hv (hn p.1) p.2.2
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  change IsMarkovKernel (wrappedPhysicalBookRowsKernel kind t (c i) (wrappedPrivateActualGate c n i)
    (wrappedPrivateActualGate_measurable c n i) (fun _ _ => wrappedCloudActivation_properties.2.2.2.1 _)
    cloud (wrappedPrivateCloud_measurable n ell v) base)
  exact wrappedPhysicalBookRowsKernel_markov ..

omit [Nonempty I] [∀ i : I, Nonempty {j : I // j≠i}] [DecidableEq I] in
theorem wrapped_actual_bundle_book_marginal (μ : Measure (WrappedPrivateBook m n))
    [IsProbabilityMeasure μ] (κ : Kernel (WrappedPrivateBook m n) (Fin N → Euc (r+m)))
    [IsMarkovKernel κ] :
    (μ ⊗ₘ κ).map Prod.fst=μ := Measure.fst_compProd μ κ

theorem wrapped_actual_dataset_given_all_books_after_forgetting_selectors
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : Fin N → TrainingKind) (t : Fin N → ℝ)
    (b : I → WrappedPrivateBook m n) :
    let A := fun i => wrappedPrivateActualGate c n i (b i)
    let cloud := fun i => wrappedPrivateActualCloud n ell v (b i)
    let base := physicalShiftGaussian v (0:Euc m)
    let μ := wrappedGatedAmbientPrior c A cloud base
    let κ := fun i => wrappedPrivateActualRows c n hn hl hv kind t i
    let w := (Fintype.card I:ℝ≥0∞)⁻¹
    (∑ j : Fin N → I, (∏ _l : Fin N,w) •
      (Measure.pi (fun i => κ i (b i))).map (fun rows l => rows (j l) l)) =
      Measure.pi (fun l => diffusionObservation (kind l) (t l) μ) := by
  intro A cloud base μ κ w
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  have hC (i : I) : IsProbabilityMeasure (cloud i) :=
    wrapped_cloud_probability hl hv (hn (b i).1) (b i).2.2
  have hA (i : I) : Measurable (A i) := (wrappedPrivateActualGate_measurable c n i).comp measurable_prodMk_left
  have hB (i : I) (y : Euc r) : A i y∈Icc 0 1 := wrappedCloudActivation_properties.2.2.2.1 _
  have hκ (i : I) : κ i (b i)=
    Measure.pi (fun l => wrappedTrueLocalObservation (kind l) (t l) c A cloud base i) := rfl
  simp_rw [hκ]
  exact wrapped_prospective_physical_observations_exact kind t c A hA hB cloud hC base

end
end DiffusionLower.Revision20261203
