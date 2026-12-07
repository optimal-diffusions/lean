import DiffusionLower.Backup.ScorePhysicalLaw

/-! # Exact transport of physical row majorants to the implemented schedule
The independently reviewed transport contract was released on 2026-10-17.
This conditional transport does not assume an abstract implementation law or
infer a uniform row bound from an averaged estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def scheduledPhysicalMajorant (delta G : ℝ) (k : ℕ) (c : Euc d → ℝ≥0∞) (xp : Euc d) : ℝ≥0∞ :=
  c ((scheduleMean delta G (k+1))⁻¹ • xp)

theorem measurable_scheduledPhysicalMajorant (delta G : ℝ) (k : ℕ)
    {c : Euc d → ℝ≥0∞} (hc : Measurable c) :
    Measurable (scheduledPhysicalMajorant delta G k c) := hc.comp (by fun_prop)

theorem lintegral_scheduledPhysicalMajorant (π : Measure (Euc d))
    {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ)
    {c : Euc d → ℝ≥0∞} (hc : Measurable c) :
    (∫⁻ xp, scheduledPhysicalMajorant delta G k c xp ∂scheduledTrueLaw π delta G (k+1))=
      ∫⁻ y, c y ∂smoothed π (scheduleTime delta G k+scheduledIncrement delta G k) := by
  rw [scheduleTime_add_increment,← scheduledTrueLaw_inverse_dilation π hd hG (k+1),
    lintegral_map hc (by fun_prop)]
  rfl

theorem scheduledPhysicalMajorant_row_ae (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (delta G B : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    {f : Query d → Euc d} (hf : Measurable f) (k : ℕ)
    (c : Euc d → ℝ≥0∞)
    (hrow : ∀ᵐ y ∂smoothed π (scheduleTime delta G k+scheduledIncrement delta G k),
      klDiv (reverseKernel π (scheduleTime delta G k) (scheduledIncrement delta G k) y)
        (physicalApproxKernel f (scheduleTime delta G k) (scheduledIncrement delta G k) B y) ≤ c y) :
    ∀ᵐ xp ∂scheduledTrueLaw π delta G (k+1),
      klDiv (scheduledReverseRow π delta G k xp)
        (scoreStepKernel (scheduledStepParameters delta G B hd hG hB k) f xp) ≤
          scheduledPhysicalMajorant delta G k c xp := by
  rw [scheduleTime_add_increment,← scheduledTrueLaw_inverse_dilation π hd hG (k+1)] at hrow
  have ha := ae_of_ae_map (show AEMeasurable
    (fun xp : Euc d => (scheduleMean delta G (k+1))⁻¹ • xp)
      (scheduledTrueLaw π delta G (k+1)) from (by fun_prop : Measurable _).aemeasurable) hrow
  filter_upwards [ha] with xp hxp
  rw [scheduledScoreStep_kl_physical π delta G B hd hG hB hf k xp]
  exact hxp

/-- Package an explicit physical majorant for the existing actual scheduled KL interface. -/
theorem scheduledPhysicalMajorant_transport (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (delta G B : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    {f : Query d → Euc d} (hf : Measurable f) (k : ℕ)
    (c : Euc d → ℝ≥0∞) (hc : Measurable c)
    (hrow : ∀ᵐ y ∂smoothed π (scheduleTime delta G k+scheduledIncrement delta G k),
      klDiv (reverseKernel π (scheduleTime delta G k) (scheduledIncrement delta G k) y)
        (physicalApproxKernel f (scheduleTime delta G k) (scheduledIncrement delta G k) B y) ≤ c y)
    {L : ℝ≥0∞}
    (hint : (∫⁻ y, c y ∂smoothed π (scheduleTime delta G k+scheduledIncrement delta G k)) ≤ L) :
    Measurable (scheduledPhysicalMajorant delta G k c) ∧
    (∀ᵐ xp ∂scheduledTrueLaw π delta G (k+1), klDiv (scheduledReverseRow π delta G k xp)
      (scoreStepKernel (scheduledStepParameters delta G B hd hG hB k) f xp) ≤
        scheduledPhysicalMajorant delta G k c xp) ∧
    (∫⁻ xp, scheduledPhysicalMajorant delta G k c xp ∂scheduledTrueLaw π delta G (k+1)) ≤ L := by
  refine ⟨measurable_scheduledPhysicalMajorant delta G k hc,
    scheduledPhysicalMajorant_row_ae π delta G B hd hG hB hf k c hrow,?_⟩
  rw [lintegral_scheduledPhysicalMajorant π hd hG k hc]
  exact hint

end DiffusionLower.Backup
