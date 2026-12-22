import SqrtDiffusion.CurrentMatching.WindowWeightedFamily
import DiffusionLower.Revision20261203.PreprocessingFirstExecution

/-! The clean-data all-background ledger for the current all-positive
radial-cutoff family and the actual combined adaptive execution. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.SquareRoot.Revised DiffusionLower.Cloud.Revised
variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def programCleanKernel (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) (f : PositiveQuery d → Euc d) : Kernel (PairData d N) (Euc d) :=
  (outputGivenData A μ (fun _ : Unit => f)).comap (Prod.mk ()) measurable_prodMk_left

theorem programCleanKernel_markov
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : PositiveQuery d → Euc d) (hf : Measurable f) :
    IsMarkovKernel (programCleanKernel A μ f) := by
  let _ := outputGivenData_markov A μ (hid:=fun _ : Unit => f)
    (show Measurable (fun p : Unit × PositiveQuery d => f p.2) from hf.comp measurable_snd)
  unfold programCleanKernel
  infer_instance

theorem programCleanKernel_apply
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (D : PairData d N) :
    programCleanKernel A μ f D=μ.map (fun w => A.result f (D,w)) :=
  outputGivenData_apply A μ (hf.comp measurable_snd) () D

def programCleanLoss
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {esc : ℝ} (I : Input d d 1 esc) : ℝ :=
  let _ := programCleanKernel_markov A μ I.positiveOracle I.measurable_positiveOracle
  ∫ D, totalVariationDistance I.target (programCleanKernel A μ I.positiveOracle D) ∂trainingLaw N I.prior

theorem programCleanLoss_enn
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {esc : ℝ} (I : Input d d 1 esc) :
    let _ := programCleanKernel_markov A μ I.positiveOracle I.measurable_positiveOracle
    (∫⁻ D, ENNReal.ofReal (totalVariationDistance I.target (programCleanKernel A μ I.positiveOracle D))
      ∂trainingLaw N I.prior)=ENNReal.ofReal (programCleanLoss A μ I) := by
  intro hMark
  have hInt := integrable_conditional_TV_kernel (trainingLaw N I.prior)
    (Kernel.const (PairData d N) I.target) (programCleanKernel A μ I.positiveOracle)
  exact (ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall (fun D => totalVariationDistance_nonneg I.target
      (programCleanKernel A μ I.positiveOracle D)))).symm

theorem current_combined_background_bound
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hd : 1≤d)
    {b esc κ τ : ℝ} (hb : 0<b) (hb1 : b≤1/2) (he : 0<esc) (he1 : esc≤1) (hκ : 0<κ)
    (Q : ℝ≥0∞) (S : Set (Input d d 1 esc))
    (hClass : allTimePointwiseClass d d 1 esc⊆S)
    (hAS : ∀ I∈S, ∀ᵐ p ∂(trainingLaw N I.prior).prod μ, A.Halts I.positiveOracle p)
    (hCount : ∀ I∈S, A.expectedCount I.positiveOracle ((trainingLaw N I.prior).prod μ)≤Q)
    (hRisk : ∀ I∈S, programCleanLoss A μ I≤τ) :
    ENNReal.ofReal ((1-Real.exp (-recognitionMissRate*d))*b)≤
      ENNReal.ofReal ((1+1024*(Real.log 2+2)/κ)*Real.sqrt (currentScoreLog esc/d))*Q+
      ENNReal.ofReal (2*Real.exp (-(falseHitRate-κ)*d))+
      ENNReal.ofReal τ/(ENNReal.ofReal (1-b))^N := by
  let K := currentSizeCount d κ
  let X := DyadicHidden d K
  let ν := dyadicHiddenLaw d K
  let _ := isProbabilityMeasure_dyadicHiddenLaw hd (currentSizeCount_pos d κ)
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0<d by omega)
  have hb' : b<1 := by linarith
  let I : X → Input d d 1 esc := fun h => weightedDyadicInput hd he hb hb' h
  let J := currentReferenceInput hd he.le
  have hI : ∀ h, I h∈S := fun h => hClass (weightedDyadicInput_mem hd he hb hb' h)
  have hJ : J∈S := hClass (currentReferenceInput_pointwise hd he.le)
  let hid : X → PositiveQuery d → Euc d := fun h q => weightedDyadicOracle h b esc q.val.1 q.val.2
  have hhid : Measurable (fun p : X × PositiveQuery d => hid p.1 p.2) :=
    (measurable_weightedDyadicOracle hd b esc).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  let W := fun h => {q : PositiveQuery d | hid h q≠J.positiveOracle q}
  let Γ := fun h : X => dyadicPrivateSet h
  have hW : MeasurableSet {p : X × PositiveQuery d | p.2∈W p.1} :=
    (measurableSet_eq_fun hhid (J.measurable_positiveOracle.comp measurable_snd)).compl
  have hΓ := measurableSet_joint_dyadicPrivateSet d K
  have hVis (q : PositiveQuery d) : ν {h | q∈W h}≤
      ENNReal.ofReal ((1+1024*(Real.log 2+2)/κ)*Real.sqrt (currentScoreLog esc/d)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (weighted_revelation_rate hd hb hb1 hκ q.property he he1 q.val.2)
  have hBlind (x : Euc d) : ν {h | x∈Γ h}≤ENNReal.ofReal (2*Real.exp (-(falseHitRate-κ)*d)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (dyadicHiddenLaw_private_hit hd hκ.le x)
  have hHalt : ((trainingLaw N (Cloud.Revised.reference d)).prod μ) {p | A.Halts J.positiveOracle p}ᶜ=0 := by
    exact (hAS J hJ)
  have hR := combined_background_query_budget A μ ν (Cloud.Revised.reference d)
    (fun h : X => empiricalPrior h.2) (fun h => isProbabilityMeasure_empiricalPrior (by positivity) h.2)
    (p:=ENNReal.ofReal (1-b)) (q:=ENNReal.ofReal b) (τ:=ENNReal.ofReal τ)
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
    J.measurable_positiveOracle hhid hW hΓ
    (fun h q hq => not_ne_iff.mp hq) hVis hBlind hHalt
    (fun h => (I h).target) (fun h => inferInstance)
    (fun h => weighted_private_mass hd hb.le (by linarith) h)
  have hRisk' :
      let _ := outputGivenData_markov A μ hhid
      ∀ h : X, (∫⁻ D, ENNReal.ofReal (totalVariationDistance (I h).target (outputGivenData A μ hid (h,D)))
        ∂trainingLaw N (ENNReal.ofReal (1-b) • Cloud.Revised.reference d+
          ENNReal.ofReal b • empiricalPrior h.2))≤ENNReal.ofReal τ := by
    intro hMark h
    let _ := programCleanKernel_markov A μ (I h).positiveOracle (I h).measurable_positiveOracle
    have hEq (D : PairData d N) : outputGivenData A μ hid (h,D)=programCleanKernel A μ (I h).positiveOracle D := by
      rw [outputGivenData_apply A μ hhid h D,
        programCleanKernel_apply A μ (I h).positiveOracle (I h).measurable_positiveOracle D]
      rfl
    simp_rw [hEq]
    change (∫⁻ D, ENNReal.ofReal (totalVariationDistance (I h).target
      (programCleanKernel A μ (I h).positiveOracle D)) ∂trainingLaw N (I h).prior)≤_
    rw [programCleanLoss_enn A μ (I h)]
    exact ENNReal.ofReal_le_ofReal (hRisk (I h) (hI h))
  exact (hR hRisk').trans (add_le_add
    (add_le_add (mul_le_mul' le_rfl (hCount J hJ)) le_rfl) le_rfl)

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
