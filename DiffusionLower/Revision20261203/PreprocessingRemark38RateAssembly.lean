import DiffusionLower.Revision20261203.PreprocessingRemark38Bulk

/-! Endpoint assembly for (3.15). There is a single explicit external
input: the true nondegenerate original-protocol TV square-root theorem.
Until that theorem is provided, this is a reduction, not the full rate. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3400000

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem OriginalUniformGuarantees.for_TV {C : ℝ}
    {A : OriginalPrep d N Ω S} {F : OriginalFresh d N S Λ}
    {kind : TrainingKind} {offline : Measure Ω} {fresh : Measure Λ}
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {useH : Bool} {α : ℝ} {P q : ℝ≥0∞}
    (H : OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q) :
    OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh false α P q := by
  refine ⟨H.offline_bound,H.fresh_bound,?_⟩
  intro I hI
  cases useH
  · exact H.loss_bound I hI
  · let ν := originalTrainingLaw (N:=N) kind δ I.prior offline
    have h1 := ambientConditionalLoss_integrable false A F fresh I ν
    have h2 := ambientConditionalLoss_integrable true A F fresh I ν
    exact (integral_mono h1 h2 (ambientConditionalLoss_TV_le_H A F fresh I)).trans (H.loss_bound I hI)

theorem original_remark38_full_rate_of_nondegenerate_TV
    (hMiddle : ∃ dM : ℕ, ∃ CM cM bM αM eM : ℝ,
      0<cM ∧ 0<bM ∧ 0<αM ∧ 0<eM ∧
        ∀ (d N : ℕ) (_ : dM≤d)
        (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
        (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
        (δ esc α : ℝ) (_ : 0<δ) (_ : δ≤1) (_ : 0<esc) (_ : esc≤eM) (_ : 0<α) (_ : α≤αM)
        (P q : ℝ≥0∞) (_ : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (bM*d)))
        (_ : ¬remark38DegenerateRegime d false α esc),
        OriginalUniformGuarantees (δ:=δ) (esc:=esc) CM A F kind offline fresh false α P q →
        ENNReal.ofReal (cM*remark38Middle d esc)≤q) :
    ∃ d₀ : ℕ, ∃ C₀ c b α₀ e₀ : ℝ, 0<C₀ ∧ 0<c ∧ 0<b ∧ 0<α₀ ∧ 0<e₀ ∧
      ∀ (d N : ℕ) (_ : d₀≤d)
      (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
      (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
      (useH : Bool) (δ esc α C : ℝ) (_ : 0<δ) (_ : δ≤1) (_ : 0≤esc) (_ : esc≤e₀) (_ : 0<α) (_ : α≤α₀)
      (_ : C₀≤C) (P q : ℝ≥0∞)
      (_ : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (b*d))),
      OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q →
      ENNReal.ofReal (c*remark38Rate d esc (remark38Tolerance useH α))≤q := by
  obtain ⟨dM,CM,cM,bM,αM,eM,hcM,hbM,hαM,heM,hWrapped⟩ := hMiddle
  obtain ⟨dB,cB,αB,hcB,hαB,hB1,hBulk⟩ := original_remark38_constant_and_bulk (Ω:=Ω) (Λ:=Λ) (S:=S)
  obtain ⟨dD,cD,αD,hcD,hαD,_,hDeg⟩ := original_remark38_degenerate_full_rate (Ω:=Ω) (Λ:=Λ) (S:=S)
  let d₀ := max dM (max dB dD)
  let C₀ := max labeledBothScoreC CM
  let α₀ := min αM (min αB αD)
  let c := min cM (min cB cD)
  let b := min bM remark38PrepayExponent
  have hC₀ : 0<C₀ := ((by norm_num : (0:ℝ)<3072).trans_le labeledBothScoreC_ge).trans_le (le_max_left _ _)
  have hc : 0<c := lt_min hcM (lt_min hcB hcD)
  refine ⟨d₀,C₀,c,b,α₀,eM,hC₀,hc,lt_min hbM remark38PrepayExponent_pos,lt_min hαM (lt_min hαB hαD),heM,?_⟩
  intro d N hd A F kind offline fresh hOff hFresh useH δ esc α C hδ hδ1 he he0 hα hα0 hC P q hBudget HG
  have hBM := remark38_count_budget_mono (min_le_left bM remark38PrepayExponent) hBudget
  have hBP := remark38_count_budget_mono (min_le_right bM remark38PrepayExponent) hBudget
  have hC' : labeledBothScoreC≤C := (le_max_left _ _).trans hC
  have hC3072 : 3072≤C := labeledBothScoreC_ge.trans hC'
  let u := remark38Tolerance useH α
  by_cases hD : remark38DegenerateRegime d useH α esc
  · have hDd : dD≤d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
    have haD : α≤αD := hα0.trans ((min_le_right _ _).trans (min_le_right _ _))
    have H := hDeg d N hDd A F kind offline fresh useH δ esc α C hδ hδ1 he hα haD hC3072 P q hBP hD HG
    have hc' : c≤cD := (min_le_right _ _).trans (min_le_right _ _)
    have hR : 0≤remark38Rate d esc u := zero_le_one.trans (le_max_left _ _)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc' hR)).trans H
  · have hBd : dB≤d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
    have haB : α≤αB := hα0.trans ((min_le_right _ _).trans (min_le_left _ _))
    have HB := hBulk d N hBd A F kind offline fresh useH δ esc α C hδ hδ1 he hα haB hC' P q hBP HG
    have hu : 0<u := remark38Tolerance_pos useH hα
    have hB0 : 0≤remark38Bulk d esc u := by unfold remark38Bulk; positivity
    have hcB' : c≤cB := (min_le_right _ _).trans (min_le_left _ _)
    refine remark38_scaled_rate_max hc.le
      ((ENNReal.ofReal_le_ofReal hcB').trans HB.1) ?_
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcB' hB0)).trans HB.2)
    have huα : u≤α := remark38Tolerance_le useH hα (haB.trans (hB1.trans (by norm_num)))
    have hDT : ¬remark38DegenerateRegime d false α esc := by
      intro h
      apply hD
      rcases h with h | h
      · exact Or.inl (huα.trans h)
      · exact Or.inr h
    have he' : 0<esc := by
      apply lt_of_le_of_ne he
      intro h
      apply hD
      exact Or.inr (by rw [← h]; exact (by norm_num : (0:ℝ)^2≤0).trans (exp_nonneg _))
    have hMd : dM≤d := (le_max_left _ _).trans hd
    have hTV := HG.for_TV.restrict hδ ((le_max_right labeledBothScoreC CM).trans hC)
    have HM := hWrapped d N hMd A F kind offline fresh δ esc α hδ hδ1 he' he0 hα
      (hα0.trans (min_le_left _ _)) P q hBM hDT hTV
    have h0 : 0≤remark38Middle d esc := by unfold remark38Middle; split <;> positivity
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)).trans HM

end
end DiffusionLower.Revision20261203
