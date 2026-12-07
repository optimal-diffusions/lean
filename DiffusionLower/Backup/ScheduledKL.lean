import DiffusionLower.Backup.ScheduledChains

/-!
# Integrated KL assembly for the actual scheduled algorithm

This is an explicitly conditional assembly theorem. The local analysis must
still construct and bound the measurable majorants under the true rows.
Neither a local accuracy certificate nor a termination claim is an algorithm
parameter or an assumption of its construction.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower.Backup
variable {d : ℕ}

def chronologicalMajorant {K : ℕ} (c : Fin K → Euc d → ℝ≥0∞) (i : ℕ) : Euc d → ℝ≥0∞ :=
  if hi : i < K then c (reverseIndex K i hi) else fun _ => 0

theorem measurable_chronologicalMajorant {K : ℕ} (c : Fin K → Euc d → ℝ≥0∞)
    (hc : ∀ k, Measurable (c k)) (i : ℕ) : Measurable (chronologicalMajorant c i) := by
  unfold chronologicalMajorant
  split
  · exact hc _
  · exact measurable_const

private theorem reverseIndex_sum {K : ℕ} (F : Fin K → ℝ≥0∞) :
    (∑ i ∈ Finset.range K, if hi : i < K then F (reverseIndex K i hi) else 0) =
      ∑ k : Fin K, F k := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dite_eq_left,Fin.isLt]
  have he (i : Fin K) : reverseIndex K i.val i.isLt = Fin.revPerm i := by
    apply Fin.ext
    rw [reverseIndex_val,Fin.revPerm_apply,Fin.val_rev]
    omega
  calc
    _ = ∑ i : Fin K, F (Fin.revPerm i) := Finset.sum_congr rfl (fun i _ => congrArg F (he i))
    _ = _ := Equiv.sum_comp Fin.revPerm F

/-- Conditional target-first assembly, with actual measurable state-dependent row errors. -/
theorem scheduledScoreAlgorithm_kl_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (delta T G B : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    (f : Query d → Euc d) (hf : Measurable f)
    (c : Fin (scheduleCount delta T G) → Euc d → ℝ≥0∞) (hc : ∀ k, Measurable (c k))
    (hrow : ∀ k, ∀ᵐ y ∂scheduledTrueLaw π delta G (k.val+1),
      klDiv (scheduledReverseRow π delta G k.val y)
        (scoreStepKernel ((scheduledScoreProgram delta T G B hd hG hB).params k) f y) ≤ c k y) :
    klDiv (smoothed π delta)
      ((scoreSamplerLaw d (scheduledScoreProgram delta T G B hd hG hB)).map
        ((scoreSamplerAlgorithm (scheduledScoreProgram delta T G B hd hG hB)).result f)) ≤
      klDiv (scheduledTrueLaw π delta G (scheduleCount delta T G))
        (gaussianInitialization (d := d) (Real.sqrt (scheduleNoiseSq delta G (scheduleCount delta T G)))) +
      ∑ k : Fin (scheduleCount delta T G), ∫⁻ y, c k y ∂scheduledTrueLaw π delta G (k.val+1) := by
  let K := scheduleCount delta T G
  let S := scheduledScoreProgram delta T G B hd hG hB
  let μ := scheduledTrueLaw π delta G K
  let ν := gaussianInitialization (d := d) (Real.sqrt S.initialVariance)
  let P := scheduledReferenceChronology π delta T G
  let Q := scoreActualChronology S f
  let : ∀ i, IsMarkovKernel (P i) := fun i => scheduledReferenceChronology_isMarkov π hd hG T i
  let : ∀ i, IsMarkovKernel (Q i) := fun i => scoreActualChronology_isMarkov S f hf i
  have hpoint : ∀ i, ∀ᵐ y ∂SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ P i,
      klDiv (P i y) (Q i y) ≤ chronologicalMajorant c i y := by
    intro i
    by_cases hi : i < K
    · have hi' : i < scheduleCount delta T G := hi
      have htrue := scheduledReferenceChronology_chainLaw π hd hG T i (by omega)
      change SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ P i = _ at htrue
      rw [htrue,← reverseIndex_next_node K i hi]
      simpa only [P,Q,S,K,scheduledReferenceChronology,scoreActualChronology,chronologicalMajorant,
        dite_eq_left hi'] using hrow (reverseIndex K i hi)
    · have hi' : ¬ i < scheduleCount delta T G := hi
      exact Filter.Eventually.of_forall (fun y => by
        simp only [P,Q,scheduledReferenceChronology,scoreActualChronology,chronologicalMajorant,
          dite_eq_right hi',klDiv_self,le_refl])
  have hchain := SqrtDiffusion.Algorithm.V3KL.Aux.klDiv_chainLaw_le μ ν P Q
    (chronologicalMajorant c) (measurable_chronologicalMajorant c hc) hpoint K
  have hsum : (∑ i ∈ Finset.range K, ∫⁻ y, chronologicalMajorant c i y
      ∂SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ P i) =
      ∑ k : Fin K, ∫⁻ y, c k y ∂scheduledTrueLaw π delta G (k.val+1) := by
    calc
      _ = ∑ i ∈ Finset.range K, if hi : i < K then
          ∫⁻ y, c (reverseIndex K i hi) y
            ∂scheduledTrueLaw π delta G ((reverseIndex K i hi).val+1) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [dite_eq_left hi',chronologicalMajorant,dite_eq_left hi']
        have htrue := scheduledReferenceChronology_chainLaw π hd hG T i (by omega)
        change SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ P i = _ at htrue
        rw [htrue,reverseIndex_next_node K i hi']
      _ = _ := reverseIndex_sum (fun k => ∫⁻ y, c k y ∂scheduledTrueLaw π delta G (k.val+1))
  rw [hsum] at hchain
  have htrue := scheduledReferenceChronology_chainLaw π hd hG T K (le_refl K)
  change SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ P K = _ at htrue
  have htrue0 : SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw μ P K = scheduledTrueLaw π delta G 0 := by
    simpa only [K,Nat.sub_self] using htrue
  rw [htrue0] at hchain
  have hpost := klDiv_map_le (scheduledTrueLaw π delta G 0)
    (SqrtDiffusion.Algorithm.V3KL.Aux.chainLaw ν Q K)
    (show Measurable (fun x : Euc d => Real.sqrt (1+delta) • x) by fun_prop)
  have houtput := scoreSamplerAlgorithm_chronological_result_law S f hf
  change (scoreSamplerLaw d S).map ((scoreSamplerAlgorithm S).result f) = _ at houtput
  rw [houtput,← scheduledTrueLaw_output π hd]
  exact hpost.trans hchain

end DiffusionLower.Backup
