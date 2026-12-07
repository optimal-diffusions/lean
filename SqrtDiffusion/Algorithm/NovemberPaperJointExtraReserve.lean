import SqrtDiffusion.Predictor.NovemberPaperScheduleInverseScale
import SqrtDiffusion.Predictor.NovemberPaperScheduleShrink
import SqrtDiffusion.Algorithm.NovemberPaperProbeUpper
import SqrtDiffusion.Algorithm.NovemberPaperVisitCapReserve

/-! Fix a single source schedule, selector precision and cap calibration
before choosing spatial dimension, noise variance or error tolerance. -/

noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins SqrtDiffusion.Posterior

/-- A single sufficiently large confidence supplies the source step, both
sides of the selector precision interval, the physical cap's scalar reserves, and an arbitrary fixed extra quadratic
reserve for independent predictor or corrector margins. -/
theorem paper_joint_source_selector_cap_parameters_with_reserve
    {a b Csp cs floor rate CBank rExtra : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hsp : 0 < Csp)
    (hcs : 0 < cs) (hfloor : 0 < floor) (hBank : 0 < CBank) (hrExtra : 0 < rExtra) :
    ∃ I : ℝ, 0 < I ∧ ∃ Cmin : ℝ, 512 ≤ Cmin ∧ ∀ {C : ℝ}, Cmin ≤ C →
      ∃ P : PaperSchedule (32*(16+C)) (160*(16+C)) (1/32) (32*(16+C)) a b Csp,
      ∃ Acap : ℕ, ∃ CM : ℝ,
        1/P.step ≤ I*C^3 ∧ P.step ≤ rExtra/C^2 ∧ 0 < CM ∧ 4000000*C ≤ (Acap:ℝ) ∧
        C*P.step ≤ (1/16200000:ℝ)^2 ∧
        Real.log (52*(2*C/P.step+1)) ≤ C-5 ∧
        194560000000000*(2*(Acap:ℝ)+3) ≤ CM*P.step ∧
        (let R := conditioningRadiusCoefficient (1/32) (16+C) rate*(1+floor)*(1+C)
         cs*P.step ≤ 1 ∧ cs*P.step ≤ min (1/(32*R)) ((1/32)/(8*C)) ∧
           cs*P.step ≤ (1/8:ℝ)^2/(72^2*2*CBank*R)) ∧
        (∀ {L D : ℝ}, 1 ≤ L → 0 ≤ D → D ≤ 2*Real.exp L →
          Real.log (60000000*(C*D)^2) ≤ C*L) ∧
        (∀ {L η d dstar r ξ : ℝ}, 1 ≤ L → 0 < η → 0 < dstar+L → 1 ≤ d → dstar ≤ d →
          0 < r → r ≤ 1 → 0 < ξ → ξ ≤ 1 → L = Real.log (d/(η*r*ξ)) →
          Real.exp (-floor*(C*L)) ≤ cs*η*P.step/(2*(C*L)*(dstar+L))) := by
  obtain ⟨A,hA,hschedule⟩ := paperSchedule_at_P1_confidence ha hb hsp
  obtain ⟨rSel,hrSel,hSel⟩ := paper_selector_upper_precision_reserve
    (cs := cs) (floor := floor) (rate := rate) (CBank := CBank) hcs hfloor.le hBank
  let r : ℝ := min rExtra (min rSel ((1/16200000:ℝ)^2))
  have hr : 0 < r := lt_min hrExtra (lt_min hrSel (by norm_num))
  let I := max A (1/r)
  have hI : 0 < I := hA.trans_le (le_max_left _ _)
  obtain ⟨Ccap,hCcap,hCap⟩ := paper_visit_cap_confidence_reserves hI
  let C1 := 2*(max 0 (Real.log (4*I/cs))+3)/floor
  let C2 := (16/floor)^2
  let Cmin := max Ccap (max C1 C2)
  have hCmin := hCcap.trans (le_max_left Ccap (max C1 C2))
  refine ⟨I,hI,Cmin,hCmin,?_⟩
  intro C hC
  have hCcap' : Ccap ≤ C := (le_max_left _ _).trans hC
  have hC1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hC2 : C2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have hCbase : 1 ≤ C := by linarith only [hCcap,hCcap']
  obtain ⟨P0,hP0⟩ := hschedule hCbase
  obtain ⟨P,_,_,_,hStep,hInv⟩ :=
    P0.exists_reserved_step hsp.le hr hCbase hP0.le
  have hStepExtra : P.step ≤ rExtra/C^2 :=
    hStep.trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg C))
  have hStepSel : P.step ≤ rSel/C^2 :=
    hStep.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg C))
  have hStepTiny : P.step ≤ ((1/16200000:ℝ)^2)/C^2 :=
    hStep.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg C))
  obtain ⟨Acap,CM,hCM,hAreserve,H⟩ := hCap hCcap'
  obtain ⟨htiny,_,hCal,hReserve⟩ := H (ch := P.step) (L := 1) (D := 0) P.step_pos le_rfl
    le_rfl (by positivity) hInv hStepTiny
  refine ⟨P,Acap,CM,hInv,hStepExtra,hCM,hAreserve,htiny,hCal,hReserve,hSel hCbase P.step_pos hStepSel,?_,?_⟩
  · intro L D hL hD hDE
    exact (H P.step_pos hL hD hDE hInv hStepTiny).2.1
  · intro L η d dstar r ξ hL hη hD hd hstar hr hr1 hξ hξ1 hLog
    exact paper_selector_precision_floor_at_paper_dimension hfloor hcs hI hCbase hL hη hD
      P.step_pos hd hstar hr hr1 hξ hξ1 hLog hC1 hC2 hInv

end SqrtDiffusion.NovemberGridPadding.SinglePath
