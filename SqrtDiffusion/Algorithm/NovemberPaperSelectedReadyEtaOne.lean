import SqrtDiffusion.Algorithm.NovemberPaperSelectedReady
import SqrtDiffusion.Algorithm.NovemberGridUnitDissipationReady

/-! The exact selected paid row is also ready at the endpoint η=1.
The same retained-start and paid-cache tests are used; no limiting
argument or change of the executable is introduced. -/
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
theorem paperPaidRow_ready_eta_one_of_selected_good_tape {a b : ℝ}
    (hab : a < b) (hN : 0 < N)
    (k : Addr N J) (radiusOf : Addr N J → ℝ) (score : ℝ → V → V)
    (prior : Measure V) [IsProbabilityMeasure prior]
    {ca ε L L₁ D ch f rL Cclip cStart K W : ℝ}
    (hL : 1 ≤ L) (hL₁ : 2 ≤ L₁) (hDim : 1 ≤ D) (hLD : L ≤ 2*D)
    (hf : 1 ≤ f) (hch : ch ≤ 1/2)
    {m Jp r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (hcStart : 0 < cStart) (hK : 1 ≤ K)
    (hRadius : 2*(3*f+1/256) ≤ rL)
    (hTilt : 4*Real.exp 2*rL^2*ch ≤ 1/4)
    (hCut : 8*K/cStart ≤ (rL*Real.sqrt D)^2)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/cStart))*((f+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*(3*f+1/256)) ≤ Cclip)
    (hPos : 0 < radiusOf k)
    (x : V × (Fin (fullHorizonPaidCount m Jp) → V)) :
    let h := gridPhysicalStep (N := N) a b k.2
    let s := uniformClock a b k.1
    let Frow := paperPaidRowPlan hab hN 1 ca m Jp r hm hr radiusOf score
    let data := paperPaidRowData (a := a) (b := b) 1 ca (Jp := Jp) hm hr score k
    let e := Real.sqrt L
    (L₁*h*L = ch) → (L₁*h*D ≤ ch) → (h ≤ 1) →
    PicardStartingCaps prior s x.1 cStart K (f*L) W →
    x ∉ data.badRun prior (e/1024) (e/256) (ENNReal.ofReal ((e/256)^2)) (fullHorizonPaidCount m Jp) →
    (Cclip*e ≤ radiusOf k) →
    (h*(radiusOf k)^2/2 ≤ boundedLossEnergyThreshold (ε/1000)) →
    Frow.Ready prior a b 1 ε (2+L₁) k x := by
  intro h s Frow data e hstep hdim hone hsource hgood hrow henergy
  let R := rL*Real.sqrt D
  let B := 3*f+1/256
  have hh : 0 < h := gridPhysicalStep_pos hN hab k.2
  have hA : 0 ≤ (0:ℝ) := le_rfl
  obtain ⟨hAnchor,_,hp,ht⟩ := paper_ready_margins_of_good_tape (η := 1) hh (by norm_num)
    le_rfl hL hL₁ hDim hLD hA hf hch hstep (by simpa only [mul_one] using hdim)
    (by simpa only [add_zero] using hRadius) hTilt
  simp only [one_mul,zero_mul,add_zero] at hAnchor
  rw [mul_one] at ht
  have hc₀ : ‖Channel.posteriorMean prior s x.1 - Frow.cache k x‖ ≤ e/1024 := by
    rw [norm_sub_rev]
    exact ((data.notMem_badRun_iff_all_tests prior x (e/1024) (e/256)
      (ENNReal.ofReal ((e/256)^2))).mp hgood).1
  have hSmall : ‖Channel.posteriorMean prior s x.1 - Frow.cache k x‖ ≤ min R (B*Real.sqrt L) := by
    apply hc₀.trans
    exact (show e/1024 ≤ 3*(f*L)*(h*e)+e/256 by
      have H : 0 ≤ 3*(f*L)*(h*e) := by dsimp [e]; positivity
      linarith only [H,Real.sqrt_nonneg L]).trans hAnchor
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := mul_nonneg (by linarith only [hRadius,hf]) (Real.sqrt_nonneg _)
  exact Frow.ready_eta_one_of_picard_start prior a b ε (2+L₁) cStart K R L f B Cclip W k x
    hone (by linarith only [hL₁]) hcStart hK hR hL (by linarith only [hf]) hB hp hCut ht
    hClip hrow hPos (paperPaidRowPlan_mesh_terminal hab hN 1 ca m Jp r hm hr radiusOf score k).ge
    henergy hsource hSmall

end SqrtDiffusion.NovemberGridPadding.SinglePath
