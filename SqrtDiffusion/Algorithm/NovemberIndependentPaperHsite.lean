import SqrtDiffusion.Algorithm.NovemberPaperExactHistoryMargins
import SqrtDiffusion.Algorithm.NovemberPaperAdmissibleGood
import SqrtDiffusion.Algorithm.NovemberPaperExecutedSameTapeCap
import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudgetHistory

/-! Conversion of the exact history estimate to the hsite row of the
same-tape Hellinger theorem, including the physically normalized oracle. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local instance independentPaperHsiteAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

omit [DecidableEq ι] in
theorem paper_seeded_clamped_raw_site_eq_exact {N J q m Jp : ℕ}
    (prior : Measure E) [IsProbabilityMeasure prior] {C₀ η a b σa σh : ℝ}
    (hC : 0 ≤ C₀) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C₀)
    (hη : 0 ≤ η) (hab : a ≤ b) (hN : 0 < N)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    (Good : Site N → Level J → Set (E × (Fin (fullHorizonPaidCount m Jp) → E)))
    (hGood : ∀ s j,MeasurableSet (Good s j)) (pad : Draw J (Fin (fullHorizonPaidCount m Jp) → E)) (n : ℕ) :
    let oracle := Function.uncurry (Oracle.normalizedField score)
    let hf := (b-a)/(N:ℝ)
    let pick := select (N := N) (J := J) (q := q) (uniformClock a b) hf σa σh oracle
    let hpick := measurable_select (N := N) (J := J) (q := q) (uniformClock a b) hf σa σh oracle
      (Oracle.measurable_normalizedField hscore)
    let P := analyticPanelGridLaw prior hC hm hη hab N
    let K := analyticPanelGridKernel prior (a := a) (b := b) hC hm hη N
    let ν := predictorTapeLaw (ι := ι) m Jp
    let hRecord := measurable_recordPredictorTape (ι := ι) (N := N) (J := J) (V := Fin (fullHorizonPaidCount m Jp) → E)
    let Dr := seededRound pick (recordPredictorTape (N := N) (J := J) (ι := ι) (V := Fin (fullHorizonPaidCount m Jp) → E))
    let T := Measure.infinitePi (fun _ : ℕ => (probeLaw (ι := ι) q).prod ν)
    (∑ s : Site N, if s.val < N then rawVisitLaw Dr pad P T n s
        (rawBadRow Dr (goodAtAdmissibleOnly Good) s) else 0) =
      ∫⁻ h, ∑ i : Fin n, badVisitFlag i (rowGood Good i) (recordedAugmentation i n i.isLt h)
        ∂exactLaw (seededReadout (probeLaw q) pick hpick) (seededReadout ν recordPredictorTape hRecord) pad
          (pairRows K) (initialMarginal P) n := by
  intro oracle hf pick hpick P K ν hRecord Dr T
  have hD := measurable_seededRound pick recordPredictorTape hpick hRecord
  have H := analyticPanel_exactLaw_badCount_eq_sum_raw_bad Dr pad hD T ((probeLaw q).prod ν)
    (freshCuts_infinitePi _) (seededReadout (probeLaw q) pick hpick) (seededReadout ν recordPredictorTape hRecord)
    (fun z _ => seededRound_joint_row (probeLaw q) ν pick recordPredictorTape hpick hRecord z)
    prior hC hm hη hab hN n Good hGood
  refine Eq.trans ?_ H.symm
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.val < N
  · simp only [ite_eq_left hs]
    rw [rawBadRow_seededSelector_goodAtAdmissibleOnly (q := q) Good (uniformClock a b) hf σa σh
      oracle recordPredictorTape s hs]
  · simp only [ite_eq_right hs]

end SqrtDiffusion.NovemberGridPadding.SinglePath
