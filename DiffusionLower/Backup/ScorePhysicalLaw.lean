import DiffusionLower.Backup.ScorePhysicalAlgebra
import DiffusionLower.Backup.ScheduledChains

/-! # Actual physical output law of the implemented VP score step
D2/D3 of the reviewed implementation contract. The row law below is tied to
the literal rejection sampler through its already proved output theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def scoreSeedPermutation (a : ScoreRowSeed d) : IdealRowSeed d := (a.2.2,(a.2.1,a.1))

theorem scoreSeedPermutation_law :
    (scoreRowLaw d).map scoreSeedPermutation=idealPrimitiveSeedLaw d := by
  let g := stdGaussian (Euc d)
  let u := PoissonRejection.unitUniform
  have hs : MeasurePreserving (Prod.swap : Euc d × (Euc d × ℝ) → (Euc d × ℝ) × Euc d)
      (g.prod (g.prod u)) ((g.prod u).prod g) := Measure.measurePreserving_swap
  have hp : MeasurePreserving (Prod.map Prod.swap id : (Euc d × ℝ) × Euc d → (ℝ × Euc d) × Euc d)
      ((g.prod u).prod g) ((u.prod g).prod g) :=
    (Measure.measurePreserving_swap (μ := g) (ν := u)).prod (MeasurePreserving.id g)
  have ha := measurePreserving_prodAssoc u g g
  exact (ha.comp (hp.comp hs)).map_eq

theorem physicalScoreSeed_law (P : ScoreStepParameters) (f : Query d → Euc d) (y : Euc d) :
    (scoreRowLaw d).map (physicalScoreSeed P f y)=
      idealRowSeedLaw (approxCenter f P.physicalTime P.physicalIncrement y)
        (reverseVariance P.physicalTime P.physicalIncrement) := by
  have he : physicalScoreSeed P f y=idealSeedMap
      (approxCenter f P.physicalTime P.physicalIncrement y)
      (reverseVariance P.physicalTime P.physicalIncrement) ∘ scoreSeedPermutation := rfl
  rw [he,← Measure.map_map (by unfold idealSeedMap; fun_prop) (by unfold scoreSeedPermutation; fun_prop),
    scoreSeedPermutation_law,← idealRowSeedLaw_eq_map]

theorem scorePotential_physical (P : ScoreStepParameters) {f : Query d → Euc d}
    (hf : Measurable f) (y x : Euc d) :
    (∫ a, oracleRowWeight P f ((physicalStepState P f y,P.bar • x),a) ∂scoreRowLaw d)=
      physicalApproxPotential f P.physicalTime P.physicalIncrement P.clipping y x := by
  let H := fun s : IdealRowSeed d => approxClippedWeight f P.physicalTime P.physicalIncrement
    P.clipping y s.1 (x,s.2)
  have hm : Measurable H := measurable_approxClippedWeight_comp hf _ _ _
    measurable_const measurable_fst (measurable_const.prodMk measurable_snd)
  have hs : Measurable (physicalScoreSeed P f y) := by unfold physicalScoreSeed; fun_prop
  change _ = ∫ s, H s ∂idealRowSeedLaw _ _
  rw [← physicalScoreSeed_law P f y,integral_map hs.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun a => oracleRowWeight_physical P f y x a)

theorem scoreProposalGaussian_physical (P : ScoreStepParameters) (f : Query d → Euc d)
    (y : Euc d) :
    (arcGaussian (scoreCenter P (physicalStepState P f y)) P.variance).map
      (fun x : Euc d => P.bar⁻¹ • x)=
      arcGaussian (approxCenter f P.physicalTime P.physicalIncrement y)
        (reverseVariance P.physicalTime P.physicalIncrement) := by
  rw [arcGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
  rw [scoreCenter_physical,P.sqrt_variance_physical]
  congr 1
  funext z
  simp [smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ P.bar_pos.ne']

/-- Inverse dilation of the actual score-step kernel is the literal physical kernel. -/
theorem scoreStepKernel_physical (P : ScoreStepParameters) {f : Query d → Euc d}
    (hf : Measurable f) (y : Euc d) :
    (scoreStepKernel P f (P.barPlus • y)).map (fun x : Euc d => P.bar⁻¹ • x)=
      physicalApproxKernel f P.physicalTime P.physicalIncrement P.clipping y := by
  let q := arcGaussian (scoreCenter P (physicalStepState P f y)) P.variance
  let h := fun x : Euc d => ∫ a, oracleRowWeight P f ((physicalStepState P f y,x),a) ∂scoreRowLaw d
  let e : Euc d ≃ᵐ Euc d := MeasurableEquiv.smul₀ P.bar⁻¹ (inv_ne_zero P.bar_pos.ne')
  have hm : Measurable (fun p : Euc d × ScoreRowSeed d =>
      oracleRowWeight P f ((physicalStepState P f y,p.1),p.2)) :=
    (measurable_oracleRowWeight P f hf).comp (by fun_prop)
  have hh : Measurable h := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hpot : h ∘ e.symm=physicalApproxPotential f P.physicalTime P.physicalIncrement P.clipping y := by
    funext x
    change (∫ a, oracleRowWeight P f ((physicalStepState P f y,(P.bar⁻¹)⁻¹ • x),a)
      ∂scoreRowLaw d)=_
    rw [inv_inv]
    exact scorePotential_physical P hf y x
  rw [scoreStepKernel_eq_tilt P f hf,← physicalStepState]
  change (q.tilted h).map e=_
  rw [map_tilted_measurableEquiv q e hh,hpot]
  have hq : q.map e=arcGaussian (approxCenter f P.physicalTime P.physicalIncrement y)
      (reverseVariance P.physicalTime P.physicalIncrement) := scoreProposalGaussian_physical P f y
  rw [hq,physicalApproxKernel_apply hf P.physicalTime_pos P.physicalIncrement_pos]

/-- Recover the implemented VP row by the forward positive dilation. -/
theorem scoreStepKernel_eq_dilate_physical (P : ScoreStepParameters) {f : Query d → Euc d}
    (hf : Measurable f) (y : Euc d) :
    scoreStepKernel P f (P.barPlus • y)=
      Cloud.dilate P.bar (physicalApproxKernel f P.physicalTime P.physicalIncrement P.clipping y) := by
  rw [Cloud.dilate,← scoreStepKernel_physical P hf y,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,smul_smul,mul_inv_cancel₀ P.bar_pos.ne']

theorem scheduledStepParameters_physicalIncrement (delta G B : ℝ) (hd : 0 < delta)
    (hG : 1 ≤ G) (hB : 0 < B) (k : ℕ) :
    (scheduledStepParameters delta G B hd hG hB k).physicalIncrement=scheduledIncrement delta G k := by
  have hT := (scheduledStepParameters delta G B hd hG hB k).physicalTimePlus_eq
  rw [scheduledStepParameters_physicalTimePlus,scheduledStepParameters_physicalTime] at hT
  unfold scheduledIncrement
  linarith

/-- Exact extended KL conjugation for the actual scheduled implementation. -/
theorem scheduledScoreStep_kl_physical (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (delta G B : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (hB : 0 < B)
    {f : Query d → Euc d} (hf : Measurable f) (k : ℕ) (xp : Euc d) :
    klDiv (scheduledReverseRow π delta G k xp)
      (scoreStepKernel (scheduledStepParameters delta G B hd hG hB k) f xp)=
      klDiv (reverseKernel π (scheduleTime delta G k) (scheduledIncrement delta G k)
        ((scheduleMean delta G (k+1))⁻¹ • xp))
        (physicalApproxKernel f (scheduleTime delta G k) (scheduledIncrement delta G k) B
          ((scheduleMean delta G (k+1))⁻¹ • xp)) := by
  let P := scheduledStepParameters delta G B hd hG hB k
  let y := (scheduleMean delta G (k+1))⁻¹ • xp
  have hx : xp=P.barPlus • y := by
    dsimp [P,y]
    rw [scheduledStepParameters_barPlus,smul_smul,mul_inv_cancel₀ (scheduleMean_pos hd hG _).ne',one_smul]
  have hrow := scoreStepKernel_eq_dilate_physical P hf y
  rw [← hx] at hrow
  rw [hrow,scheduledReverseRow_apply]
  change klDiv (Cloud.dilate (scheduleMean delta G k) _) (Cloud.dilate (scheduleMean delta G k) _) = _
  let := reverseKernel_isMarkov π (scheduleTime_pos hd hG k) (scheduledIncrement_pos hd hG k)
  let := physicalApproxKernel_isMarkov hf P.physicalTime_pos P.physicalIncrement_pos P.clipping_pos.le
  rw [klDiv_dilate _ _ (scheduleMean_pos hd hG k).ne']
  dsimp only [P]
  rw [scheduledStepParameters_physicalTime,scheduledStepParameters_physicalIncrement]
  rfl

end DiffusionLower.Backup
