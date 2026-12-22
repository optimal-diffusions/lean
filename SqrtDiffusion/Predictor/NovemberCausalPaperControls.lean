import SqrtDiffusion.Predictor.NovemberCausalExactFlowRegularity

/-! A single retained-source gate supplies all exact-flow inputs needed by
both the actual Gaussian predictor and the post-success corrector analysis. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1300000 in
theorem retainedSourceStart_paper_controls
    (prior : Measure E) [IsProbabilityMeasure prior] {Dprior s : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    {h γ L₁ lev D f κ a b Csp cPic : ℝ}
    (P : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hκ : 1 ≤ κ) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*SelectedMargins.picardSlackCoeff (1/32) a ≤ cPic) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let KPic := Nat.ceil (cPic*L₁)
    let initial := picardSourceStartingSet prior s (κ*D) (f*lev)
    ∀ z ∈ picardRetainedStart prior initial s h γ τ p ℓ (KPic+1),
      PicardStartingCaps prior s z (1/32) (32*(κ*D)) (f*lev) (160*(κ*D)) ∧
      ExactFlowP2 prior (s := s) hDprior hm hh z γ τ
        (a*Real.sqrt lev) (SelectedMargins.velCoeff f (160*κ)*lev) ∧
      ∀ n : ℕ, ContDiffOn ℝ n (exactCenteredDisplacement prior (s := s) hDprior hm hh.le z) (Icc 0 h) := by
  dsimp only
  intro z hz
  let ℓ := Csp*L₁
  let p := P.amp*ℓ
  let τ := min h (1/(p*D))
  let KPic := Nat.ceil (cPic*L₁)
  let initial := picardSourceStartingSet prior s (κ*D) (f*lev)
  have hInit : z ∈ initial :=
    retainedStart_subset_initial initial (centeredPicardTimeDomain h γ τ)
      (picardStartScore prior s p) (ℓ-2) (KPic+1) hz
  exact ⟨picardStartingCaps_on_sourceStartingSet prior s (one_le_mul_of_one_le_of_one_le hκ hD) z hInit,
    exactFlowP2_of_retainedSourceStart_paper_schedule prior hDprior hm s z P hh hγ hγs
      hlev hlevD hD hf hκ ha haf hL₁ hsp hℓ hl hd hlog hCP hz,
    contDiffOn_exactCenteredDisplacement_of_retainedSourceStart prior hDprior hm z P hh hγ hγs
      hlev hlevD hD hf hκ ha haf hL₁ hsp hℓ hl hd hlog hCP hz⟩

end SqrtDiffusion.Predictor.NovemberCausal
