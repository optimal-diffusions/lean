import DiffusionLower.CurrentManuscript.PreprocessingDenseProperties

/-! Source proposition5034, separately from the calibrated query-rate deduction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised
universe u v w

theorem current_preprocessing_dense_properties :
    ∃ m₀ : ℕ, 128≤m₀ ∧ ∀ m≥m₀, ∀ r : ℕ, m≤r → r≤m+1 →
      ∃ c : CalibratedLabel m → Euc r, CalibratedLabeledCenterGeometry m r c ∧
      ∀ (β K : ℝ), (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤β → β≤1/2 → 1≤K →
      let E := budget m A₀ β K
      let P := currentPreprocessingBooks m β
      let ω := exp (-currentPreprocessingTailRate*m)
      IsProbabilityMeasure P ∧
      (∀ᵐ books ∂P,
        (∀ᵐ y ∂ambientLabeledDensePrior c books β, ‖y‖≤sqrt ((r+m:ℕ):ℝ)) ∧
        IsSmoothField (r+m) (exactScore (ambientLabeledDensePrior c books β)) ∧
        IsSmoothField (r+m) (fixedGateDenseRawField c books labeledAbsT β K E) ∧
        AllTimePairedLipschitz (r+m) 1 labeledBothScoreC (exactScore (ambientLabeledDensePrior c books β))
          (fixedGateDenseRawField c books labeledAbsT β K E) ∧
        (∀ t, 0<t → ENNReal.ofReal t*(∫⁻ y, ENNReal.ofReal
          (‖fixedGateDenseRawField c books labeledAbsT β K E t y-exactScore (ambientLabeledDensePrior c books β) t y‖^2)
          ∂smoothed (ambientLabeledDensePrior c books β) t)≤ENNReal.ofReal (2*(17*E)+ω)) ∧
        ∀ seen : Finset (CalibratedLabel m),
          β*(1-ω)*(1-(seen.card:ℝ)/labeledPublicSize m)≤
            (smoothed (ambientLabeledDensePrior c books β) 1).real (denseUnseenTest c books (Finset.univ \ seen))) ∧
      (∀ (seen : Finset (CalibratedLabel m)) (y : Euc (r+m)),
        P {books | y∈denseUnseenTest c books (Finset.univ \ seen)}≤ENNReal.ofReal ω) ∧ CurrentDensePreprocessingOutputBound.{u,v,w} m r β K ω c := by
  obtain ⟨p,hp,hFamily⟩ := current_preprocessing_dense_family
  obtain ⟨q,hq,hDimension⟩ := current_preprocessing_dimension_threshold
  let m₀ := max p q
  refine ⟨m₀,hp.trans (le_max_left _ _),?_⟩
  intro m hm r hMr hRm
  have hpM : p≤m := (le_max_left p q).trans hm
  have hqM : q≤m := (le_max_right p q).trans hm
  obtain ⟨H,hσ,hD,hsize,_hdecay,hTail⟩ := hDimension m hqM r hMr hRm
  obtain ⟨c,hC,hBooks⟩ := hFamily m hpM r hMr hRm
  refine ⟨c,hC,?_⟩
  intro β K hβ0 hβ' hK E P ω
  have hb := hBooks β K hβ0 hβ' hK
  refine ⟨hb.1,hb.2.1,hb.2.2,?_⟩
  exact current_preprocessing_dense_output (by have hh := hq.trans hqM; omega) hMr hRm H hσ hD hsize hTail c hβ0 hβ' hK

end DiffusionLower.CurrentManuscript
