import SqrtDiffusion.Algorithm.NovemberPaperActualGoodInputs
import SqrtDiffusion.Algorithm.NovemberPaperAdmissibleGood
import SqrtDiffusion.Algorithm.NovemberPaperReadyAllDissipation
import SqrtDiffusion.Algorithm.NovemberPaperUnitCutFromSharedRadius

/-! The exact good-set charged by the history proof is a Ready set for
the literal executed row at either dissipation case. -/
open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Corrector.November
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local instance readyActualGoodDecidableAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

set_option maxHeartbeats 3200000 in
theorem paper_ready_from_actual_retained_good
    (prior : Measure V) [IsProbabilityMeasure prior] {Dprior a b η ca σh ε : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hab : a < b) (hN : 0 < N)
    {γ L₁ D f κ amp bLog Csp cPic kt r₀ rL Cclip : ℝ}
    (P : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hη : 0 < η) (hη1 : η ≤ 1) (hca : 0 ≤ ca)
    (hγ : 0 < γ) (hγs : γ ≤ 1/16) (hD : 1 ≤ D)
    (hf1 : 1 ≤ f) (hκ : 1 ≤ κ) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hL₁ : 2 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*L₁))
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) amp ≤ cPic)
    {m Jp r : ℕ} (hm : 0 < m) (hJp : 0 < Jp) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {cj cr : ℝ} (hcj : 0 ≤ cj)
    (hJcut : (1/2:ℝ)^Jp ≤ cj*η*Real.sqrt η)
    (hRcut : (1/2:ℝ)^r ≤ cr*Real.sqrt η)
    (hFit : amp*cr ≤ 1/256) (hStartup : amp*cj/γ ≤ 1/256)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hkt : 1 ≤ kt) (hr₀ : 0 ≤ r₀) (hCclip : 0 < Cclip)
    (score : ℝ → V → V) :
    let hf := (b-a)/(N:ℝ)
    let fV := SelectedMargins.velCoeff f (160*κ)
    let ch := P.step
    let u := forwardMomentsExp (1/32)
    let R := candidateRetainedSet (N := N) (J := J) prior a b D κ f σh γ (P.amp*(Csp*L₁))
      (Csp*L₁) (Nat.ceil (cPic*L₁))
    let e := fun j : Level J => Real.sqrt (η*(4*σh/step hf j.val))
    let G := gridPredictorTapeGood (Jp := Jp) prior a b η ca hm hr
      (Function.uncurry (Oracle.normalizedField score))
      (fun _ j => e j/1024) (fun _ j => e j/256) (fun _ j => ENNReal.ofReal ((e j/256)^2))
    let PG := fun s j => if Allowed N J s.val j.val then G s j else univ
    let Good := goodAtAdmissibleOnly (retainedPredictorGood R PG)
    let radiusOf : Addr N J → ℝ := fun k => Cclip*e k.2
    ch ≤ 1/2 → 2*(3*fV+amp+1/256) ≤ rL → 4*Real.exp 2*rL^2*ch ≤ 1/4 →
    generalClipLower (1/32) amp fV ≤ Cclip → unitClipLower (1/32) fV ≤ Cclip →
    forwardMomentsConst (1/32)*(32*κ+2*amp^2) ≤ kt → kt ≤ r₀^2 →
    ch ≤ forwardMomentsTauStar (1/32) →
    r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) → ch^2 ≤ u →
    kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 →
    8*((17+u)*kt)/(u/6) ≤ rL^2 → 63*fV*ch ≤ 1/2 →
    (∀ (k : Addr N J), Allowed N J k.1.val k.2.val →
      let h := step hf k.2.val
      let L := 4*σh/h
      1 ≤ L ∧ L ≤ 2*D ∧ L₁*h*L = ch ∧ L₁*h*Real.sqrt D ≤ ch ∧ L₁*η*h*D ≤ ch ∧
        h*(radiusOf k)^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000)) →
    ∀ (k : Addr N J), ∀ x ∈ Good k.1 k.2,
      admissible k.1 k.2 ∧
        (paperPaidRowPlan hab hN η ca m Jp r hm hr radiusOf score).Ready prior a b η ε (2+L₁) k x := by
  intro hf fV ch u R e G PG Good radiusOf hch hRadius hTilt hClip hClip1 hTube hr0sq htime hsmall hquad
    hTail hCut hShort hRates k x hx
  obtain ⟨hadm,hGood⟩ := mem_goodAtAdmissibleOnly.mp hx
  have hAllowed := (BackwardCharging.admissible_iff_allowed _ _).mp hadm
  obtain ⟨hL,hLD,hStep,hStepD,hDim,hEnergy⟩ := hRates k hAllowed
  have hlen : gridPhysicalStep (N := N) a b k.2 = step hf k.2.val :=
    BackwardCharging.physicalLength_eq_step hf k.2
  have hL₁' : 1 ≤ L₁ := by linarith only [hL₁]
  obtain ⟨_,hP1,hP2,hSmooth,hData⟩ :=
    paper_retained_predictor_good_inputs prior hDprior hmom hab hN k hAllowed P
      hγ hγs hD hf1 hκ ha haf hL₁' hsp hℓ hlog hCP hm hr score x
      (by simpa only [hlen] using hL) (by simpa only [hlen] using hLD)
      (by simpa only [hlen] using hStep) (by simpa only [hlen] using hStepD) hGood
  have hk₀ : 1 ≤ 32*κ := by linarith only [hκ]
  have hFv : 1 ≤ fV := by dsimp [fV,SelectedMargins.velCoeff]; linarith only [hf1,hκ]
  have hFv' : f ≤ fV := by dsimp [fV,SelectedMargins.velCoeff]; linarith only [hf1,hκ]
  have hCp : 0 < P.amp*Csp := mul_pos P.amp_pos hsp
  have hPara : (P.amp*Csp)*ch ≤ 1 := by linarith only [P.step_bound,P.small.one]
  have hUnitCut := paper_corrector_unit_cut_from_shared_radius
    (by norm_num : (0:ℝ)<1/32) (zero_le_one.trans hk₀) (zero_le_one.trans hD) hTube hCut
  refine ⟨hadm,?_⟩
  refine paperPaidRow_ready_of_shared_local_margins hab hN k radiusOf score prior
    (cp := P.amp*Csp) hDprior hmom hη hη1 hca (by simpa only [hlen] using hL) hL₁
    hD (by simpa only [hlen] using hLD) ha hFv hch hm hJp hr0 hr hγ (by norm_num)
    hk₀ hkt hr₀ hCclip hCp hRadius hTilt ?_ hClip hClip1 hcj hJcut hRcut hFit hStartup hStencil x
    (by simpa only [hlen] using hStep) (by simpa only [hlen] using hDim)
    hTube hr0sq htime hsmall hquad hTail hCut hUnitCut hShort hPara hP1 ?_ (hSmooth (r+2))
    hData (by simp only [radiusOf,e,hlen]) (by simpa only [hlen] using hEnergy)
  · exact mul_le_mul_of_nonneg_right hFv' (zero_le_one.trans (by simpa only [hlen] using hL))
  · simpa only [mul_assoc] using hP2

end SqrtDiffusion.NovemberGridPadding.SinglePath
