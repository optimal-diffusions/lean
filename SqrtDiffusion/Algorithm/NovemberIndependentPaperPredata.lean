import SqrtDiffusion.Algorithm.NovemberIndependentPaperUniformHistory
import SqrtDiffusion.Algorithm.NovemberIndependentPaperRawCapBudget
import SqrtDiffusion.Algorithm.NovemberPaperConfidencePackage
import SqrtDiffusion.Algorithm.NovemberPaperLiteralMesh

/-! A single set of constants for all dimensions, intrinsic dimensions,
dissipation levels and accuracies. Both selector radii, both dissipations
in the corrector, the ceiling mesh, the raw untruncated cap and the full
history exception are calibrated before choosing any input data. -/
noncomputable section
open SqrtDiffusion.November SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.UniformDyadicSelector
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

abbrev paperFixedSpacing : ℝ := 8100000
abbrev paperFixedPicard : ℝ := 16
abbrev paperFixedBank : ℝ := (Real.log 5+1)/(Real.log 2/4)

theorem paper_fixed_predictor_margins :
    2*((5/4)*meshCoeff (1/32)*544+22) ≤ paperFixedSpacing ∧
    (2/paperFixedSpacing)*paperFixedSpacing+2*picardSlackCoeff (1/32) (1/512) ≤ paperFixedPicard ∧
    (1/16:ℝ)*((1/512)+1/256) ≤ 1/256 ∧
    (1/512:ℝ)*1 ≤ 1/256 ∧ (1/512:ℝ)*(1/16)/(1/16) ≤ 1/256 := by
  norm_num [paperFixedSpacing,paperFixedPicard,meshCoeff,picardSlackCoeff]

abbrev PaperFixedMeshRight (CJ Cr Cm ca : ℝ) : Prop :=
   ∀ {η : ℝ}, 0 < η → η ≤ 1 →
     let t := Real.log (Real.exp 1/η)
     let r := Nat.ceil (Cr*t)
     let Jp := paperPaidDepth CJ η
     let m := paperPaidRows Cr Cm η
     0 < r ∧ 0 < Jp ∧ 0 < m ∧ 2*r^2 ≤ m ∧ 8*(r:ℝ)^2 ≤ (1/16)*(m:ℝ) ∧
       (1/2:ℝ)^Jp ≤ (1/16)*η*Real.sqrt η ∧ (1/2:ℝ)^r ≤ 1*Real.sqrt η ∧
       ca*η*(m:ℝ) ≤ 1

theorem paper_fixedBank_pos : 0 < paperFixedBank := by
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  have := Real.log_pos (by norm_num : (1:ℝ)<5)
  dsimp only [paperFixedBank]; positivity

theorem paper_raw_cap_coarse_eq_step (T D σ η : ℝ) :
    paperCoarseStep T D σ η = step (T/(paperGridCount T D σ:ℝ)) (paperGridDepth T D σ η) := by
  simp only [paperCoarseStep,paperFineStep,step,cells,Nat.cast_pow,Nat.cast_ofNat]

abbrev PaperRawCapNumericalRight (C ch CM : ℝ) : Prop :=
  ∀ {d ds η δ ξ : ℝ}, 2 ≤ d → 1 ≤ ds → ds ≤ d →
      0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 →
      let L := paperQueryLog d η δ ξ
      let T := paperQueryHorizon d δ ξ
      let D := ds+L
      let x := C*L
      let σ := ch/(4*x)
      let N := paperGridCount T D σ
      let J := paperGridDepth T D σ η
      let m := prescribedCap CM T (step (T/(N:ℝ)) J) J x ds
      (m:ℝ)*(180*Real.exp 1*(16:ℝ)^(-(2+x))+4*Real.exp (-x)) ≤ ξ^2

structure PaperUniversalPredata where
  CJ : ℝ
  Cr : ℝ
  Cm : ℝ
  ca : ℝ
  I : ℝ
  C : ℝ
  J_pos : 0 < CJ
  r_pos : 0 < Cr
  m_pos : 0 < Cm
  ca_pos : 0 < ca
  I_pos : 0 < I
  C_large : 512 ≤ C
  bankLarge : 2*paperFixedBank*96^2/(1:ℝ)^2 ≤ C
  schedule : PaperConfidencePackage (1/512) ca (2/paperFixedSpacing) paperFixedSpacing
    1 1 1 paperFixedBank I C
  capGuardChosen : schedule.capA = explicitOverflowGuard C
  capCoeffChosen : schedule.capCoeff = explicitOverflowCM I C
  mesh : PaperFixedMeshRight CJ Cr Cm ca
  numerical : PaperNumericalRight C I 1 paperFixedPicard CJ Cr Cm paperFixedSpacing 1
  history : PaperHistoryRight C I 1 paperFixedPicard CJ Cr Cm paperFixedSpacing 1 1
  rawCapNumerical : PaperRawCapNumericalRight C schedule.source.step schedule.capCoeff

/-- Constants are picked once, even before asking for the finite index
type; the conclusion holds for all higher confidence levels too. -/
theorem exists_paper_universal_predata :
    ∃ C₀ : ℝ, 512 ≤ C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
      ∃ P : PaperUniversalPredata, P.C=C := by
  obtain ⟨CJ,Cr,Cm,ca,hJ,hr,hm,hca,hMesh⟩ :=
    paper_literal_paid_mesh_calibration (γ := 1/16) (cj := 1/16) (cr := 1)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨I,hI,Cs,hCs,hSch⟩ := exists_paper_confidence_package
    (amp := 1/512) (ca := ca) (bLog := 2/paperFixedSpacing) (Csp := paperFixedSpacing)
    (cs := 1) (floor := 1) (rate := 1) (CBank := paperFixedBank)
    (by norm_num) hca (by norm_num) (by norm_num) (by norm_num) (by norm_num) paper_fixedBank_pos
  obtain ⟨Ct,_,hNum⟩ := paper_actual_numerical_budget hI.le (Cq := 1) (by norm_num)
    (CPic := paperFixedPicard) (by norm_num) hJ.le hr.le hm.le (Csp := paperFixedSpacing) (by norm_num)
    (c := 1) (by norm_num)
  obtain ⟨CmCap,_,hCap⟩ := paper_corrector_budget_at_uncropped_prescribedCap hI
  let bank := 2*paperFixedBank*96^2/(1:ℝ)^2
  let C₀ := max Cs (max Ct (max CmCap bank))
  refine ⟨C₀,hCs.trans (le_max_left _ _),?_⟩
  intro C hC
  have hs := (le_max_left _ _).trans hC
  have h512 := hCs.trans hs
  have h1 : 1 ≤ C := by linarith only [h512]
  have hrest := (le_max_right _ _).trans hC
  have ht := (le_max_left _ _).trans hrest
  have hrest' := (le_max_right _ _).trans hrest
  have hcap := (le_max_left _ _).trans hrest'
  have hbank := (le_max_right _ _).trans hrest'
  obtain ⟨P⟩ := hSch hs
  obtain ⟨guard,pos,res,_⟩ := explicitOverflowCM_bounds hI h1 P.source.step_pos P.inverseStep
  let Q := { P with capA := explicitOverflowGuard C, capCoeff := explicitOverflowCM I C,
                     capCoeffPos := pos, capAReserve := guard, capReserve := res }
  have hN : PaperNumericalRight C I 1 paperFixedPicard CJ Cr Cm paperFixedSpacing 1 := hNum ht
  have hHist : PaperHistoryRight C I 1 paperFixedPicard CJ Cr Cm paperFixedSpacing 1 1 := paper_history_right_of_uniform_numerical h1 hJ.le hr.le hm.le
    (c := 1) (cs := 1) (by norm_num) (by norm_num) (by norm_num) hN
  have hRaw : PaperRawCapNumericalRight C Q.source.step Q.capCoeff := by
    intro d ds η δ ξ hd hds hdsd hη hη1 hδ hδ1 hξ hξ4 L T D x σ N J m
    have h := (hCap hcap hd hds hdsd hη hη1 hδ hδ1 hξ hξ4
      P.source.step_pos P.localMargins.step_one P.inverseStep).2.2.2
    simpa only [m,N,J,σ,x,D,T,L,Q,paper_raw_cap_coarse_eq_step] using h
  exact ⟨⟨CJ,Cr,Cm,ca,I,C,hJ,hr,hm,hca,hI,h512,hbank,Q,rfl,rfl,hMesh,hN,hHist,hRaw⟩,rfl⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
