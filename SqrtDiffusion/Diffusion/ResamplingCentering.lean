import SqrtDiffusion.Diffusion.ResamplingMoments
import SqrtDiffusion.Probability.FiniteOrthogonalMaximum
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Strong centering on the full-base posterior-draw filtration

The entire original Brownian path is retained at every index. The centering
statement concerns posterior draws; it makes no Brownian freshness assertion.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × VectorPath a b ι
local notation "History" => RecordedHistory Base E

/-- Prefix sigma algebra with the full original base, including its future path. -/
def resamplingDrawFiltration (N : ℕ) : Filtration (Fin (N+1))
    (inferInstance : MeasurableSpace (History N)) where
  seq j := MeasurableSpace.comap (frestrictLe₂ (show j.val≤N by have := j.isLt; omega)) inferInstance
  mono' := by
    intro i j hij
    let R : History j.val → History i.val := frestrictLe₂ (show i.val≤j.val from hij)
    have hR : Measurable R := measurable_frestrictLe₂ _
    have he : (frestrictLe₂ (show i.val≤N by have := i.isLt; omega) : History N → History i.val) =
        R ∘ frestrictLe₂ (show j.val≤N by have := j.isLt; omega) := rfl
    change MeasurableSpace.comap (frestrictLe₂ (show i.val≤N by have := i.isLt; omega) : History N → History i.val) inferInstance ≤ _
    rw [he,←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hR.comap_le
  le' j := (measurable_frestrictLe₂ _).comap_le

theorem measurable_resamplingPrefix_at (j : Fin (N+1)) :
    Measurable[resamplingDrawFiltration (ι := ι) (a := a) (b := b) N j]
      (frestrictLe₂ (show j.val≤N by have := j.isLt; omega) : History N → History j.val) :=
  comap_measurable _

theorem measurable_resamplingBase_at (j : Fin (N+1)) :
    Measurable[resamplingDrawFiltration (ι := ι) (a := a) (b := b) N j]
      (recordedBase N : History N → Base) :=
  (measurable_recordedBase j.val).comp (measurable_resamplingPrefix_at j)

theorem measurable_resamplingFluctuation_at (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n)) :
    Measurable[resamplingDrawFiltration (2^n) j.succ]
      (resamplingFluctuation prior eta hab n j) := by
  exact ((Channel.measurable_posteriorFluctuation prior).comp
    ((measurable_const.prodMk ((measurable_resamplingCurrentPair eta (dyadicMeshWidth a b n)
      (dyadicResamplingTimes hab n) j.val j.isLt.le).fst)).prodMk
      (measurable_resamplingCurrentPair eta (dyadicMeshWidth a b n)
      (dyadicResamplingTimes hab n) j.val j.isLt.le).snd)).comp
    (measurable_resamplingPrefix_at j.succ)

private theorem integrable_inner_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v w : Ω → E} (hv : MemLp v 2 P) (hw : MemLp w 2 P) :
    Integrable (fun ω => inner ℝ (v ω) (w ω)) P := by
  apply (hv.norm.integrable_mul hw.norm).mono' (hv.aestronglyMeasurable.inner hw.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω => norm_inner_le_norm _ _)

/-- Genuine integrability permits the full earlier-record multiplier directly,
without truncation or a conditional-independence assumption. -/
theorem integral_resamplingStep_inner (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsFiniteMeasure μ]
    (k : ℕ) (hk : k≤N) (V : History k → E)
    (hi : Integrable (fun h : History (k+1) =>
      inner ℝ (V (frestrictLe₂ (Nat.le_succ k) h))
        (Channel.posteriorFluctuation prior (times ⟨k,by omega⟩).val
          (resamplingCurrentPair eta delta times k hk h).1
          (resamplingCurrentPair eta delta times k hk h).2))
      (resamplingHistoryLaw prior eta delta times μ (k+1))) :
    (∫ h : History (k+1),inner ℝ (V (frestrictLe₂ (Nat.le_succ k) h))
        (Channel.posteriorFluctuation prior (times ⟨k,by omega⟩).val
          (resamplingCurrentPair eta delta times k hk h).1
          (resamplingCurrentPair eta delta times k hk h).2)
      ∂resamplingHistoryLaw prior eta delta times μ (k+1)) = 0 := by
  let P := resamplingHistoryLaw prior eta delta times μ k
  let : IsFiniteMeasure P := by
    dsimp [P, resamplingHistoryLaw, finiteHistoryLaw]
    infer_instance
  let κ := resamplingStep prior eta delta times k
  let f : History (k+1) → ℝ := fun h =>
    inner ℝ (V (frestrictLe₂ (Nat.le_succ k) h))
      (Channel.posteriorFluctuation prior (times ⟨k,by omega⟩).val
        (resamplingCurrentPair eta delta times k hk h).1
        (resamplingCurrentPair eta delta times k hk h).2)
  have hmp : MeasurePreserving (recordedAppend k : History k × E ≃ᵐ History (k+1)) (P ⊗ₘ κ)
      (resamplingHistoryLaw prior eta delta times μ (k+1)) := by
    refine ⟨(recordedAppend k).measurable,?_⟩
    rw [←resamplingHistoryLaw_next prior eta delta times μ k,
      Measure.map_map (recordedAppend k).measurable (recordedAppend k).symm.measurable]
    simp
  have hif : Integrable (f ∘ recordedAppend k) (P ⊗ₘ κ) :=
    (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
  change (∫ h,f h ∂resamplingHistoryLaw prior eta delta times μ (k+1))=0
  rw [←hmp.integral_comp' f]
  change (∫ x,(f ∘ recordedAppend k) x ∂P ⊗ₘ κ)=0
  rw [Measure.integral_compProd hif]
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro h
  change (∫ X,inner ℝ (V (frestrictLe₂ (Nat.le_succ k) (recordedAppend k (h,X))))
    (Channel.posteriorFluctuation prior (times ⟨k,by omega⟩).val
      (resamplingCurrentPair eta delta times k hk (recordedAppend k (h,X))).1
      (resamplingCurrentPair eta delta times k hk (recordedAppend k (h,X))).2) ∂κ h)=0
  simp only [resamplingCurrentPair,recordedAppend_restrict,recordedAppend_last]
  rw [show κ h = Channel.posterior prior (times ⟨k,by omega⟩).val
    (resamplingState eta delta times k hk h) from resamplingStep_apply prior eta delta times hk h]
  rw [integral_inner ((Channel.memLp_posteriorFluctuation prior _ _ 1).integrable (by norm_num))]
  simp [Channel.integral_posteriorFluctuation]

/-- Every genuinely L2 earlier full-record vector is orthogonal to the next
posterior draw fluctuation on the single original terminal carrier. -/
theorem resamplingFluctuation_earlierL2Orthogonal (prior : Measure E)
    [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    EarlierL2Orthogonal (dyadicResamplingHistoryLaw prior eta hab.le n (2^n))
      (resamplingDrawFiltration (2^n)) (resamplingFluctuation prior eta hab.le n) := by
  intro j V hV hVLp
  let T := dyadicResamplingTimes hab.le n
  let delta := dyadicMeshWidth a b n
  let μ := (Channel.outputLaw prior a).prod (vectorPathLaw hab.le ι)
  let P (k : ℕ) := resamplingHistoryLaw prior eta delta T μ k
  let R : History (2^n) → History j.val := frestrictLe₂ j.isLt.le
  have hVR : Measurable[MeasurableSpace.comap R inferInstance] V := hV
  obtain ⟨v,hv,he⟩ := hVR.exists_eq_measurable_comp
  have hp : (P (2^n)).map R=P j.val :=
    resamplingHistoryLaw_prefix prior eta delta T μ j.isLt.le
  have hvlp : MemLp v 2 (P j.val) := by
    rw [←hp]
    apply (memLp_map_measure_iff hv.aestronglyMeasurable
      (measurable_frestrictLe₂ j.isLt.le).aemeasurable).mpr
    change MemLp (v ∘ R) 2 (P (2^n))
    rw [←he]
    exact hVLp
  let r : History (j.val+1) → History j.val := frestrictLe₂ (Nat.le_succ j.val)
  have hvr : MemLp (v ∘ r) 2 (P (j.val+1)) :=
    hvlp.comp_measurePreserving ⟨measurable_frestrictLe₂ _,
      resamplingHistoryLaw_prefix prior eta delta T μ (Nat.le_succ j.val)⟩
  let U : History (j.val+1) → E := fun h =>
    Channel.posteriorFluctuation prior (dyadicMeshPoint a b n j.val)
      (resamplingCurrentPair eta delta T j.val j.isLt.le h).1
      (resamplingCurrentPair eta delta T j.val j.isLt.le h).2
  have hULp : MemLp U 2 (P (j.val+1)) :=
    (memLp_joint_posteriorFluctuation prior _).comp_measurePreserving
      ⟨measurable_resamplingCurrentPair eta delta T j.val j.isLt.le,
        dyadicResamplingCurrentPair_law prior eta heta hab n j.val j.isLt.le⟩
  let f : History (j.val+1) → ℝ := fun h => inner ℝ (v (r h)) (U h)
  have hfi : Integrable f (P (j.val+1)) := integrable_inner_of_memLp hvr hULp
  have hf0 : (∫ h,f h ∂P (j.val+1))=0 :=
    integral_resamplingStep_inner prior eta delta T μ j.val j.isLt.le v hfi
  have hprefix := integrable_resamplingHistoryLaw_prefix prior eta delta T μ
    (show j.val+1≤2^n by have := j.isLt; omega) f hfi
  have hex : (fun h => inner ℝ (V h) (resamplingFluctuation prior eta hab.le n j h)) =
      f ∘ frestrictLe₂ (show j.val+1≤2^n by have := j.isLt; omega) := by
    funext h
    simp only [he,Function.comp_apply,f,U,r,R,resamplingFluctuation,resamplingTerminalPair]
    rfl
  rw [hex]
  exact hprefix.2.trans hf0

/-- The product is genuinely integrable before the strong centering identity. -/
theorem integrable_inner_resamplingFluctuation (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n))
    {V : History (2^n) → E} (hV : MemLp V 2 (dyadicResamplingHistoryLaw prior eta hab.le n (2^n))) :
    Integrable (fun h => inner ℝ (V h) (resamplingFluctuation prior eta hab.le n j h))
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  integrable_inner_of_memLp hV (memLp_resamplingFluctuation prior eta heta hab n j)

end SqrtDiffusion.Diffusion
