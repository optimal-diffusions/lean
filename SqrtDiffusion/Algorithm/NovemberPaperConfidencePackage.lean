import SqrtDiffusion.Algorithm.NovemberPaperJointExtraReserve
import SqrtDiffusion.Algorithm.NovemberPaperCommonLocalMargins

/-! Simultaneous confidence specialization. The extra reserve is chosen
before the inverse-step envelope, so neither localization nor the clip
constraint introduces a circular confidence choice. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins SqrtDiffusion.Posterior

structure PaperConfidencePackage
    (amp ca bLog Csp cs floor rate CBank I C : ℝ) where
  source : PaperSchedule (32*(16+C)) (160*(16+C)) (1/32) (32*(16+C)) amp bLog Csp
  capA : ℕ
  capCoeff : ℝ
  kt : ℝ
  r0 : ℝ
  rL : ℝ
  clip : ℝ
  localMargins : PaperCommonLocalMargins ca amp C source.step kt r0 rL clip
  inverseStep : 1/source.step ≤ I*C^3
  capCoeffPos : 0 < capCoeff
  capAReserve : 4000000*C ≤ (capA:ℝ)
  capStep : C*source.step ≤ (1/16200000:ℝ)^2
  capLog : Real.log (52*(2*C/source.step+1)) ≤ C-5
  capReserve : 194560000000000*(2*(capA:ℝ)+3) ≤ capCoeff*source.step
  selectorUnit : cs*source.step ≤ 1
  selectorPrec : let R := conditioningRadiusCoefficient (1/32) (16+C) rate*(1+floor)*(1+C)
    cs*source.step ≤ min (1/(32*R)) ((1/32)/(8*C))
  selectorBank : let R := conditioningRadiusCoefficient (1/32) (16+C) rate*(1+floor)*(1+C)
    cs*source.step ≤ (1/8:ℝ)^2/(72^2*2*CBank*R)
  capDimension : ∀ {L D : ℝ}, 1 ≤ L → 0 ≤ D → D ≤ 2*Real.exp L →
    Real.log (60000000*(C*D)^2) ≤ C*L
  selectorFloor : ∀ {L η d ds r ξ : ℝ}, 1 ≤ L → 0 < η → 0 < ds+L → 1 ≤ d → ds ≤ d →
    0 < r → r ≤ 1 → 0 < ξ → ξ ≤ 1 → L = Real.log (d/(η*r*ξ)) →
    Real.exp (-floor*(C*L)) ≤ cs*η*source.step/(2*(C*L)*(ds+L))

theorem exists_paper_confidence_package {amp ca bLog Csp cs floor rate CBank : ℝ}
    (ha : 0 < amp) (hca : 0 < ca) (hb : 0 ≤ bLog) (hsp : 0 < Csp)
    (hcs : 0 < cs) (hfloor : 0 < floor) (hBank : 0 < CBank) :
    ∃ I : ℝ, 0 < I ∧ ∃ Cmin : ℝ, 512 ≤ Cmin ∧ ∀ {C : ℝ}, Cmin ≤ C →
      Nonempty (PaperConfidencePackage amp ca bLog Csp cs floor rate CBank I C) := by
  obtain ⟨ρ,hρ,H⟩ := paper_common_local_reserve ha.le hca
  obtain ⟨I,hI,Cmin,hMin,hSchedule⟩ := paper_joint_source_selector_cap_parameters_with_reserve
    (rate := rate) ha hb hsp hcs hfloor hBank hρ
  refine ⟨I,hI,Cmin,hMin,?_⟩
  intro C hC
  have h1 : 1 ≤ C := by linarith only [hMin,hC]
  obtain ⟨P,A,CM,hInv,hExtra,hCM,hA,hTiny,hCal,hRes,⟨hUnit,hPrec,hBankPrec⟩,hDim,hFloor⟩ :=
    hSchedule hC
  obtain ⟨kt,r0,rL,clip,hLocal⟩ := H h1 P.step_pos hExtra
  exact ⟨⟨P,A,CM,kt,r0,rL,clip,hLocal,hInv,hCM,hA,hTiny,hCal,hRes,hUnit,hPrec,hBankPrec,hDim,hFloor⟩⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
