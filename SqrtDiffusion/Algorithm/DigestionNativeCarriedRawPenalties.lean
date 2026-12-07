import SqrtDiffusion.Algorithm.DigestionNativeBankSiteSource
import SqrtDiffusion.Algorithm.DigestionMaskedNominalMSE

/-! The actual fixed-a selected and predictor history ledgers share one
numerical and learned-score bound. The same bank ledger also governs the
actual timeout comparison, with no artificial input score requirements. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Digestion
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local instance nativeCarriedRawAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by unfold Allowed; infer_instance

set_option maxHeartbeats 1300000 in
theorem Parameters.native_carried_raw_penalties (p : Parameters) {d : ℕ}
    (g : p.GridSetup d) {Csp cPic : ℝ} (sizes : p.UniformLedgerSizes d Csp cPic)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (hη : 0 < p.eta) (hδ : 0 < p.delta) {εsc : ℝ} (hRisk : HeatScoreRisk prior p.delta score εsc)
    (hIntr : Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support ≤ p.ds)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1) (hsp : 1 ≤ Csp)
    (hEll : 2 ≤ p.ell d) (hlogσ : -Real.log p.cSigma ≤ p.ell d)
    (hBankTail : Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-(p.ell d)) ≤ 1/24)
    (hSmallA : 4*p.cSigma ≤ min (1/(32*nativeBankRadiusCoefficient 17)) ((1/32:ℝ)/8))
    (hSmallB : 4*p.cSigma ≤ (1/8:ℝ)^2/(72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient 17)) :
    let c := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let q := p.selectorCount d
    let ell := p.ell d
    let L₁ := ell/Csp
    let D' := 4*c.D
    let K := ⌈cPic*L₁⌉₊
    let hf := c.hf N
    let np := fullHorizonPaidCount c.m c.Jp
    let ch := 4*p.cSigma/Csp
    let er := ENNReal.ofReal (εsc^2)
    let oracle := Function.uncurry (Oracle.normalizedField score)
    let bank := fun s : Site N => gaussianSiteSourceBudget J q prior oracle c.a c.b
      (siteCoefficient (J:=J) hf c.precision s) c.sigma D' 17 ell ell (2*ell) 1 s
    let Ret := ((K+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D'*ENNReal.ofReal (Real.exp (-ell/2))
    let Pred := fun j : Level J =>
      actualPredNum np L₁ + ENNReal.ofReal (c.stepAt N j)*(actualTapeCoeff np L₁ c.eta ch*er)
    let Num := nativeSourceNum N J K q np D' ell Csp
    let Gain := globalNativeScore J (c.b-c.a) (nativeBankFactor 17 p.cSigma*ell^3/p.eta)
      (nativePredictorFactor np p.cSigma*ell/p.eta)
    (∀ s : Site N, s.val < N →
      ((Channel.outputLaw prior (uniformClock c.a c.b s)).prod (probeLaw (ι := Fin d) q))
        (fixedBankBad (J := J) prior c.a c.b c.precision c.sigma oracle s) ≤ bank s) ∧
    ((∑ s : Site N, if s.val < N then
      (ENNReal.ofReal (Real.exp (-ell))+bank s)+
      (∑ j : Level J, if Allowed N J s.val j.val then Ret+Pred j else 0)
      else 0) ≤ ENNReal.ofReal (Num+Gain*εsc^2)) ∧
    ((∑ s : Site N, if s.val < N then bank s else 0) ≤ ENNReal.ofReal (Num+Gain*εsc^2)) := by
  intro c N J q ell L₁ D' K hf np ch er oracle bank Ret Pred Num Gain
  let S := nativeBankFactor 17 p.cSigma*ell^3/p.eta
  let P := nativePredictorFactor np p.cSigma*ell/p.eta
  let sNum := ENNReal.ofReal (Real.exp (-ell))+actualSelectorNum q ell 1
  let pNum := actualPredNum np L₁
  let T := c.b-c.a
  let src := fun (s : Site N) => ENNReal.ofReal (Real.exp (-ell))+bank s
  have hh := g.fine_pos.le
  have hT : (N:ℝ)*hf = T := by
    change (N:ℝ)*((c.b-c.a)/(N:ℝ)) = _
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr g.count.ne')
  have hD0 : 0 ≤ D' := by
    change 0 ≤ 4*c.D
    linarith only [g.dimension]
  have he : 0 ≤ ell := zero_le_one.trans g.confidence
  have hS : 0 ≤ S := by unfold S nativeBankFactor; positivity
  have hP : 0 ≤ P := by unfold P nativePredictorFactor; positivity
  have hNum : 0 ≤ Num := by unfold Num nativeSourceNum; positivity
  have hGain : 0 ≤ Gain := by
    change 0 ≤ globalNativeScore J T S P
    have hT0 : 0 ≤ T := sub_nonneg.mpr g.time.le
    unfold globalNativeScore
    positivity
  have hBank (s : Site N) (hs' : s.val < N) :=
    p.native_bank_site_source g sizes prior score hs hη hδ hRisk hIntr hσ hσ1 hEll hlogσ
      hBankTail hSmallA hSmallB s hs'
  refine ⟨(fun s hs' => (hBank s hs').1),?_,?_⟩
  · have hSel (s : Site N) (hs' : s.val < N) :
        src s ≤ sNum+ENNReal.ofReal (availableWeight J hf s)*(ENNReal.ofReal S*er) := by
      have h := (hBank s hs').2
      unfold src sNum
      simpa only [← add_assoc] using add_le_add (le_refl (ENNReal.ofReal (Real.exp (-ell)))) h
    have hPred (s : Site N) (j : Level J) (_ : Allowed N J s.val j.val) :
        Pred j ≤ pNum+ENNReal.ofReal (step hf j.val)*(ENNReal.ofReal P*er) := by
      have hCoeff : actualTapeCoeff np L₁ c.eta ch = ENNReal.ofReal P :=
        native_predictor_coeff_identity he hη hσ (zero_lt_one.trans_le hsp)
      change actualPredNum np L₁ +
        ENNReal.ofReal (step hf j.val)*(actualTapeCoeff np L₁ c.eta ch*er) ≤ _
      rw [hCoeff]
    have HH := native_source_ledger_sum_raw hh hT src (fun _ _ => Ret) (fun _ j => Pred j)
      sNum Ret pNum (ENNReal.ofReal S) (ENNReal.ofReal P) er hSel (fun _ _ _ => le_rfl) hPred
    refine HH.trans ?_
    have hN := native_source_numerical_profile N J K q np hD0 he hsp (by norm_num : (0:ℝ)<1)
      sizes.bankCountLower
    change (N:ℝ≥0∞)*(sNum+((J+1:ℕ):ℝ≥0∞)*(Ret+pNum)) ≤ ENNReal.ofReal Num at hN
    have hScore := native_weighted_score_ofReal J (error:=εsc^2) (sub_nonneg.mpr g.time.le) hS hP
    change ENNReal.ofReal (((J:ℝ)+1)*T)*((ENNReal.ofReal S+ENNReal.ofReal P)*er) =
      ENNReal.ofReal (Gain*εsc^2) at hScore
    rw [hScore,ENNReal.ofReal_add hNum (mul_nonneg hGain (sq_nonneg _))]
    exact add_le_add hN le_rfl
  · have hSel (s : Site N) (hs' : s.val < N) :
        bank s ≤ sNum+ENNReal.ofReal (availableWeight J hf s)*(ENNReal.ofReal S*er) :=
      (hBank s hs').2.trans (by
        unfold sNum
        exact add_le_add (le_add_of_nonneg_left bot_le) le_rfl)
    have H := native_selector_only_sum_raw hh hT bank sNum (ENNReal.ofReal S) er hSel
    refine H.trans ?_
    have hNum' := native_source_numerical_profile N J K q np hD0 he hsp (by norm_num : (0:ℝ)<1)
      sizes.bankCountLower
    change (N:ℝ≥0∞)*(sNum+((J+1:ℕ):ℝ≥0∞)*(Ret+pNum)) ≤ ENNReal.ofReal Num at hNum'
    have hNum'' : (N:ℝ≥0∞)*sNum ≤ ENNReal.ofReal Num :=
      (mul_le_mul' le_rfl (le_add_of_nonneg_right bot_le)).trans hNum'
    have hScore := native_weighted_score_ofReal J (error:=εsc^2) (sub_nonneg.mpr g.time.le) hS hP
    change ENNReal.ofReal (((J:ℝ)+1)*T)*((ENNReal.ofReal S+ENNReal.ofReal P)*er) =
      ENNReal.ofReal (Gain*εsc^2) at hScore
    have hS' : ENNReal.ofReal (((J:ℝ)+1)*T)*(ENNReal.ofReal S*er) ≤
        ENNReal.ofReal (((J:ℝ)+1)*T)*((ENNReal.ofReal S+ENNReal.ofReal P)*er) :=
      mul_le_mul' le_rfl (mul_le_mul' (le_add_of_nonneg_right bot_le) le_rfl)
    rw [hScore] at hS'
    rw [ENNReal.ofReal_add hNum (mul_nonneg hGain (sq_nonneg _))]
    exact add_le_add hNum'' hS'

end SqrtDiffusion.Algorithm.Digestion
