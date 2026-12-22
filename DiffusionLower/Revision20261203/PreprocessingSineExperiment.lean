import DiffusionLower.Revision20261203.PreprocessingSineAdaptiveFresh
import DiffusionLower.Revision20261203.PreprocessingJointExposure

/-! One actual draw from the small-smoothing hard family, including
clean/noised training, the true offline transcript, and the fresh seed. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 350000

variable {r k N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

abbrev SineOfflineSeed (r N : ℕ) (Ω : Type*) :=
  (Fin N → SineNoisyTrainingLatent r) × Ω
abbrev SineHistory (r k N : ℕ) (Ω : Type*) :=
  SineOfflineSeed r N Ω × SineBooks r k
abbrev SineOffline (r N : ℕ) (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] :=
  Algorithm ((Fin N → SineReply r) × Ω) (SineQuery r) (SineReply r) S
abbrev SineFresh (r N : ℕ) (S Λ : Type*) [MeasurableSpace S] [MeasurableSpace Λ] :=
  Algorithm (((Fin N → SineReply r) × S) × Λ) (SineQuery r) (SineReply r) (SineReply r)

structure SineExperiment (r k N : ℕ) (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] where
  offline : SineOffline r N Ω S
  time : Fin N → ℝ
  mask : ℝ
  cutoffTime : ℝ
  cutoffLo : ℝ
  cutoffHi : ℝ
  minFreq : ℝ
  spacing : ℝ

namespace SineExperiment
variable (E : SineExperiment r k N Ω S)

def frequency (i : Fin k) : ℝ := E.minFreq*E.spacing^(i:ℕ)
def oracle : SineBooks r k → SineQuery r → SineReply r :=
  sineMaskedSplitScore E.mask E.cutoffTime E.cutoffLo E.cutoffHi E.minFreq E.spacing Finset.univ
def dataset (p : SineHistory r k N Ω) : Fin N → SineReply r :=
  actualSineDataset E.mask E.frequency E.time p.1.1 p.2
def exposure (p : SineHistory r k N Ω) : Finset (Orthant r) :=
  exposedThroughOffline E.offline (fun i => trueOrthant (p.1.1 i).1.1)
    p.1.2 (E.dataset p) (E.oracle p.2) (fun q => some (sineOracleIndex q))
def offlineInput (p : SineHistory r k N Ω) : (Fin N → SineReply r) × Ω :=
  (E.dataset p,p.1.2)
def saved (p : SineHistory r k N Ω) : (Fin N → SineReply r) × S :=
  (E.dataset p,E.offline.result (E.oracle p.2) (E.offlineInput p))
def offlineCost (p : SineHistory r k N Ω) : ℝ≥0∞ :=
  E.offline.queryCount (E.oracle p.2) (E.offlineInput p)
def output (F : SineFresh r N S Λ) (p : SineHistory r k N Ω × Λ) : SineReply r :=
  F.result (E.oracle p.1.2) (E.saved p.1,p.2)
def onlineCost (F : SineFresh r N S Λ) (p : SineHistory r k N Ω × Λ) : ℝ≥0∞ :=
  F.queryCount (E.oracle p.1.2) (E.saved p.1,p.2)
def prior (X : SineBooks r k) : Measure (Euc (r+1)) :=
  physicalSinePrior E.mask (fun j => (X j).1) (fun j => E.frequency (X j).2)
def target (δ : ℝ) (p : SineHistory r k N Ω) : Measure (SineReply r) :=
  (smoothed (E.prior p.2) δ).map physicalSineCoordinates
def test (δ : ℝ) (p : SineHistory r k N Ω × SineReply r) : ℝ :=
  sineLatentSignedTest E.frequency δ (Finset.univ \ E.exposure p.1) p.1.2 p.2

theorem measurable_oracle : Measurable (fun p : SineBooks r k × SineQuery r => E.oracle p.1 p.2) :=
  sineMaskedSplitScore_joint_measurable _ _ _ _ _ _ _
theorem measurable_dataset : Measurable E.dataset := by
  let g : SineHistory r k N Ω → SineBooks r k × (Fin N → SineNoisyTrainingLatent r) :=
    fun p => (p.2,p.1.1)
  have hg : Measurable g := measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  exact (actualSineDataset_joint_measurable _ _ _).comp hg

theorem measurable_exposure_cells (J : Finset (Orthant r)) :
    MeasurableSet {p | E.exposure p=J} := by
  let seedTy := SineOfflineSeed r N Ω
  let j : seedTy → Fin N → Orthant r := fun p i => trueOrthant (p.1 i).1.1
  have hj (i : Fin N) : Measurable (fun p => j p i) := orthantForOutput_measurable r |>.comp
    ((measurable_fst.comp measurable_fst).comp ((measurable_pi_apply i).comp measurable_fst))
  let pick : SineQuery r → Option (Orthant r) := fun q => some (sineOracleIndex q)
  have hPick (i : Orthant r) : MeasurableSet {q | pick q=some i} := by
    have he : {q | pick q=some i}=sineOracleIndex ⁻¹' {i} := by ext q; simp [pick]
    rw [he]
    exact sineOracleIndex_measurable (measurableSet_singleton _)
  exact joint_exposed_history_cells E.offline E.dataset E.measurable_dataset j hj Prod.snd
    measurable_snd E.oracle E.measurable_oracle pick hPick J

theorem measurable_saved : Measurable E.saved := by
  let g : SineHistory r k N Ω → SineBooks r k × ((Fin N → SineReply r) × Ω) :=
    fun p => (p.2,E.offlineInput p)
  have hg : Measurable g := measurable_snd.prodMk
    (E.measurable_dataset.prodMk (measurable_snd.comp measurable_fst))
  let f : SineBooks r k × ((Fin N → SineReply r) × Ω) → S :=
    fun p => E.offline.result (E.oracle p.1) p.2
  have hf : Measurable f := E.offline.measurable_result E.measurable_oracle
  change Measurable (fun p : SineHistory r k N Ω => (E.dataset p, f (g p)))
  exact E.measurable_dataset.prodMk (hf.comp hg)

theorem measurable_offlineCost : Measurable E.offlineCost := by
  let g : SineHistory r k N Ω → SineBooks r k × ((Fin N → SineReply r) × Ω) :=
    fun p => (p.2,E.offlineInput p)
  have hg : Measurable g := measurable_snd.prodMk
    (E.measurable_dataset.prodMk (measurable_snd.comp measurable_fst))
  let f : SineBooks r k × ((Fin N → SineReply r) × Ω) → ℝ≥0∞ :=
    fun p => E.offline.queryCount (E.oracle p.1) p.2
  have hf : Measurable f := measurable_family_query_count E.offline E.oracle E.measurable_oracle
  change Measurable (f ∘ g)
  exact hf.comp hg

theorem exposure_charged (p : SineHistory r k N Ω) :
    ((E.exposure p).card:ℝ≥0∞)≤(N:ℝ≥0∞)+E.offlineCost p := by
  exact exposedThroughOffline_charged _ _ _ _ _ _

private theorem measurable_fresh_input :
    Measurable (fun p : SineHistory r k N Ω × Λ => (p.1.2,(E.saved p.1,p.2))) :=
  (measurable_snd.comp measurable_fst).prodMk
    ((E.measurable_saved.comp measurable_fst).prodMk measurable_snd)

theorem measurable_output (F : SineFresh r N S Λ) : Measurable (E.output F) := by
  let f : SineBooks r k × (((Fin N → SineReply r) × S) × Λ) → SineReply r :=
    fun p => F.result (E.oracle p.1) p.2
  have hf : Measurable f := F.measurable_result E.measurable_oracle
  change Measurable (f ∘ (fun p : SineHistory r k N Ω × Λ => (p.1.2,(E.saved p.1,p.2))))
  exact hf.comp E.measurable_fresh_input

theorem measurable_onlineCost (F : SineFresh r N S Λ) : Measurable (E.onlineCost F) := by
  let f : SineBooks r k × (((Fin N → SineReply r) × S) × Λ) → ℝ≥0∞ :=
    fun p => F.queryCount (E.oracle p.1) p.2
  have hf : Measurable f := measurable_family_query_count F E.oracle E.measurable_oracle
  change Measurable (f ∘ (fun p : SineHistory r k N Ω × Λ => (p.1.2,(E.saved p.1,p.2))))
  exact hf.comp E.measurable_fresh_input

theorem measurable_test (δ : ℝ) : Measurable (E.test δ) := by
  classical
  let A := SineHistory r k N Ω × SineReply r
  let g : A → SineBooks r k × SineReply r := fun p => (p.1.2,p.2)
  have hg : Measurable g := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let f := fun J : Finset (Orthant r) => fun p : A =>
    if E.exposure p.1=J then sineLatentSignedTest E.frequency δ (Finset.univ \ J) (g p).1 (g p).2 else 0
  have hf : E.test δ=fun p => ∑ J, f J p := by
    funext p
    rw [Finset.sum_eq_single (E.exposure p.1)]
    · simp [f,test,g]
    · intro J _ hJ
      simp [f,Ne.symm hJ]
    · simp
  rw [hf]
  apply Finset.measurable_sum
  intro J _
  have h := (sineLatentSignedTest_joint_measurable E.frequency δ (Finset.univ \ J)).comp hg
  exact h.ite ((E.measurable_exposure_cells J).preimage measurable_fst) measurable_const

theorem abs_test_le_one (δ : ℝ) (p : SineHistory r k N Ω × SineReply r) :
    |E.test δ p|≤1 := by
  unfold test sineLatentSignedTest
  exact sineSignedTest_abs_le_one _ _ _ _ _

end SineExperiment
end
end DiffusionLower.Revision20261203
