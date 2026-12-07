import DiffusionLower.Backup.ScheduleProgram
import DiffusionLower.Backup.ReverseKernel
import SqrtDiffusion.Algorithm.V3KLAuxChain

/-!
# The true scheduled reverse chain and the actual chronological sampler

The reference rows are conjugates of the literal Gaussian reverse
disintegration. The actual rows are the previously implemented score calls.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Backup
variable {d : ℕ}

theorem forwardPairLaw_fst (π : Measure (Euc d)) [IsProbabilityMeasure π] (t Delta : ℝ) :
    (forwardPairLaw π t Delta).fst = smoothed π t := by
  rw [forwardPairLaw_eq,Measure.fst_map_prodMk measurable_fst (by fun_prop)]
  simp only [Measure.map_fst_prod,measure_univ,one_smul]

theorem reverseKernel_marginal (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t Delta : ℝ} (ht : 0 < t) (hDelta : 0 < Delta) :
    reverseKernel π t Delta ∘ₘ smoothed π (t+Delta) = smoothed π t := by
  let := reverseKernel_isMarkov π ht hDelta
  let := isProbabilityMeasure_smoothed π (t+Delta)
  have h := congrArg Measure.snd (reverseKernel_disintegration π ht hDelta)
  simpa only [Measure.snd_compProd,Measure.snd_map_swap,forwardPairLaw_fst] using h

def scheduledIncrement (delta G : ℝ) (k : ℕ) : ℝ :=
  scheduleTime delta G (k+1)-scheduleTime delta G k

theorem scheduledIncrement_pos {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    0 < scheduledIncrement delta G k := by
  have ht := scheduleTime_pos hd hG k
  have hr := scheduleRatio_gt_one hG
  unfold scheduledIncrement
  rw [scheduleTime_succ]
  nlinarith

theorem scheduleTime_add_increment (delta G : ℝ) (k : ℕ) :
    scheduleTime delta G k+scheduledIncrement delta G k = scheduleTime delta G (k+1) := by
  unfold scheduledIncrement
  ring

def scheduledTrueLaw (π : Measure (Euc d)) (delta G : ℝ) (k : ℕ) : Measure (Euc d) :=
  Cloud.dilate (scheduleMean delta G k) (smoothed π (scheduleTime delta G k))

instance (π : Measure (Euc d)) [IsProbabilityMeasure π] (delta G : ℝ) (k : ℕ) :
    IsProbabilityMeasure (scheduledTrueLaw π delta G k) := by
  let := isProbabilityMeasure_smoothed π (scheduleTime delta G k)
  unfold scheduledTrueLaw Cloud.dilate
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem scheduledTrueLaw_eq_vpLaw (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduledTrueLaw π delta G k = vpLaw π (scheduleMean delta G k)
      (Real.sqrt (scheduleNoiseSq delta G k)) := by
  rw [vpLaw_eq_dilate π (scheduleMean_pos hd hG k)
    (Real.sqrt_pos.mpr (scheduleNoiseSq_pos hd hG k)),effectiveVariance,
    Real.sq_sqrt (scheduleNoiseSq_pos hd hG k).le,schedule_effectiveVariance hd hG]
  rfl

def scheduledReverseRow (π : Measure (Euc d)) (delta G : ℝ) (k : ℕ) : Kernel (Euc d) (Euc d) :=
  (Kernel.deterministic (fun x : Euc d => scheduleMean delta G k • x) (by fun_prop)) ∘ₖ
    (reverseKernel π (scheduleTime delta G k) (scheduledIncrement delta G k) ∘ₖ
      Kernel.deterministic (fun xp : Euc d => (scheduleMean delta G (k+1))⁻¹ • xp) (by fun_prop))

theorem scheduledReverseRow_isMarkov (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    IsMarkovKernel (scheduledReverseRow π delta G k) := by
  let := reverseKernel_isMarkov π (scheduleTime_pos hd hG k) (scheduledIncrement_pos hd hG k)
  unfold scheduledReverseRow
  infer_instance

theorem scheduledReverseRow_apply (π : Measure (Euc d)) (delta G : ℝ) (k : ℕ) (xp : Euc d) :
    scheduledReverseRow π delta G k xp =
      (reverseKernel π (scheduleTime delta G k) (scheduledIncrement delta G k)
        ((scheduleMean delta G (k+1))⁻¹ • xp)).map (fun x => scheduleMean delta G k • x) := by
  rw [scheduledReverseRow,Kernel.comp_deterministic_eq_comap,
    Kernel.deterministic_comp_eq_map,Kernel.map_apply _ (by fun_prop)]
  rfl

theorem scheduledTrueLaw_inverse_dilation (π : Measure (Euc d)) {delta G : ℝ}
    (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    (scheduledTrueLaw π delta G k).map (fun xp => (scheduleMean delta G k)⁻¹ • xp) =
      smoothed π (scheduleTime delta G k) := by
  rw [scheduledTrueLaw,Cloud.dilate,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,smul_smul,inv_mul_cancel₀ (scheduleMean_pos hd hG k).ne']

theorem scheduledReverseRow_marginal (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduledReverseRow π delta G k ∘ₘ scheduledTrueLaw π delta G (k+1) =
      scheduledTrueLaw π delta G k := by
  rw [scheduledReverseRow,← Measure.comp_assoc,← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map,Measure.deterministic_comp_eq_map,
    scheduledTrueLaw_inverse_dilation π hd hG]
  rw [← scheduleTime_add_increment delta G k,
    reverseKernel_marginal π (scheduleTime_pos hd hG k) (scheduledIncrement_pos hd hG k)]
  rfl

theorem scheduledTrueLaw_output (π : Measure (Euc d)) {delta G : ℝ} (hd : 0 < delta) :
    Cloud.dilate (Real.sqrt (1+delta)) (scheduledTrueLaw π delta G 0) = smoothed π delta := by
  rw [Cloud.dilate,scheduledTrueLaw,Cloud.dilate,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,smul_smul,scheduleMean,scheduleTime_zero,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+delta)).ne']

/-- Chronological transition `i` goes from node `K-i` to node `K-(i+1)`. -/
def reverseIndex (K i : ℕ) (hi : i < K) : Fin K := ⟨K-(i+1),by omega⟩

theorem reverseIndex_val (K i : ℕ) (hi : i < K) :
    (reverseIndex K i hi).val = K-1-i := by change K-(i+1) = K-1-i; omega

theorem reverseIndex_next_node (K i : ℕ) (hi : i < K) :
    (reverseIndex K i hi).val+1 = K-i := by change K-(i+1)+1 = K-i; omega

def scheduledReferenceChronology (π : Measure (Euc d)) (delta T G : ℝ) (i : ℕ) :
    Kernel (Euc d) (Euc d) :=
  if hi : i < scheduleCount delta T G then
    scheduledReverseRow π delta G (reverseIndex (scheduleCount delta T G) i hi).val
  else Kernel.id

def scoreActualChronology {K : ℕ} (S : ScoreMachineProgram K) (f : Query d → Euc d) (i : ℕ) :
    Kernel (Euc d) (Euc d) :=
  if hi : i < K then scoreStepKernel (S.params (reverseIndex K i hi)) f else Kernel.id

theorem scheduledReferenceChronology_isMarkov (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (T : ℝ) (i : ℕ) :
    IsMarkovKernel (scheduledReferenceChronology π delta T G i) := by
  unfold scheduledReferenceChronology
  split
  · exact scheduledReverseRow_isMarkov π hd hG _
  · infer_instance

theorem scoreActualChronology_isMarkov {K : ℕ} (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (i : ℕ) : IsMarkovKernel (scoreActualChronology S f i) := by
  unfold scoreActualChronology
  split
  · exact scoreStepKernel_isMarkov _ f hf
  · infer_instance

theorem scheduledReferenceChronology_chainLaw (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (T : ℝ) (i : ℕ)
    (hi : i ≤ scheduleCount delta T G) :
    SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw
      (scheduledTrueLaw π delta G (scheduleCount delta T G))
      (scheduledReferenceChronology π delta T G) i =
        scheduledTrueLaw π delta G (scheduleCount delta T G-i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < scheduleCount delta T G := by omega
    rw [SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw_succ,ih (by omega),
      scheduledReferenceChronology,dite_eq_left hi',← reverseIndex_next_node _ _ hi',
      scheduledReverseRow_marginal π hd hG]
    rfl

theorem scorePrefixKernel_chainLaw {K : ℕ} (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (μ : Measure (Euc d)) (i : ℕ) (hi : i ≤ K) :
    scorePrefixKernel (d := d) S f K (le_refl K) ∘ₘ μ =
      scorePrefixKernel (d := d) S f (K-i) (by omega) ∘ₘ
        SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ (scoreActualChronology S f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < K := by omega
    rw [ih (by omega),SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw_succ,
      scoreActualChronology,dite_eq_left hi',Measure.comp_assoc]
    have hn : K-i = (K-(i+1))+1 := by omega
    simp only [hn,scorePrefixKernel,reverseIndex]

theorem scoreSamplerAlgorithm_chronological_result_law {K : ℕ} (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    (scoreSamplerLaw d S).map ((scoreSamplerAlgorithm S).result f) =
      Cloud.dilate S.outputScale (SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw
        (gaussianInitialization (d := d) (Real.sqrt S.initialVariance))
        (scoreActualChronology S f) K) := by
  rw [scoreSamplerAlgorithm_result_law S f hf]
  change scorePrefixKernel S f K (le_refl K) ∘ₘ
    gaussianInitialization (d := d) (Real.sqrt S.initialVariance) = _
  rw [scorePrefixKernel_chainLaw S f _ K (le_refl K)]
  simp only [Nat.sub_self,scorePrefixKernel,Measure.deterministic_comp_eq_map,Cloud.dilate]

end DiffusionLower.Backup
