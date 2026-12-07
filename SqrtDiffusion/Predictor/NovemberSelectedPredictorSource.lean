import SqrtDiffusion.Predictor.NovemberSelectedPredictorTape
import SqrtDiffusion.Predictor.NovemberCausalExactFlowRegularity

/-! The selected finite Picard input event supplies all three analytic
inputs of the actual predictor tape lemma, on the same origin and path. -/

open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1400000 in
/-- This is the actual finite retention set from the selected upstream
Picard theorem, not a new P1/P2 oracle. -/
theorem retainedSourceStart_predictor_inputs
    (prior : Measure E) [IsProbabilityMeasure prior] {Dprior s : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (z : E) {h γ L₁ L D f k a b Csp cPic : ℝ}
    (P : SelectedMargins.PaperSchedule f (160*k) (1/32) (32*k) a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hL : 1 ≤ L) (hLD : L ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hk : 1 ≤ k) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*L = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*SelectedMargins.picardSlackCoeff (1/32) a ≤ cPic) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let KPic := Nat.ceil (cPic*L₁)
    let initial := picardSourceStartingSet prior s (k*D) (f*L)
    z ∈ picardRetainedStart prior initial s h γ τ p ℓ (KPic+1) →
    PicardStartingCaps prior s z (1/32) (32*k*D) (f*L) (160*k*D) ∧
    ExactFlowP2 prior (s := s) hDprior hm hh z γ τ
      (a*Real.sqrt L) (SelectedMargins.velCoeff f (160*k)*L) ∧
    ∀ n : ℕ, ContDiffOn ℝ n (exactCenteredDisplacement prior (s := s) hDprior hm hh.le z)
      (Icc 0 h) := by
  dsimp only
  intro hz
  have hz₀ := retainedStart_subset_initial _ _ _ _ _ hz
  have hStart := picardStartingCaps_on_sourceStartingSet prior s
    (one_le_mul_of_one_le_of_one_le hk hD) z hz₀
  have hP2 := exactFlowP2_of_retainedSourceStart_paper_schedule prior hDprior hm s z P
    hh hγ hγs hL hLD hD hf hk ha haf hL₁ hsp hℓ hl hd hlog hCP hz
  have hSmooth := contDiffOn_exactCenteredDisplacement_of_retainedSourceStart prior hDprior hm z P
    hh hγ hγs hL hLD hD hf hk ha haf hL₁ hsp hℓ hl hd hlog hCP hz
  exact ⟨by simpa only [mul_assoc] using hStart,hP2,hSmooth⟩

/-- The measurable bad tape is exactly the negation of the cache test
and all chronological paid tests used by the deterministic accuracy
theorem. These tests are analytic events, not extra score calls. -/
theorem not_badRun_iff_paid_tests
    (prior : Measure E) [IsProbabilityMeasure prior] {r N : ℕ}
    (d : FixedPredictorData E E r) (q : E × (Fin N → E))
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) :
    q ∉ d.badRun prior cacheCut locCut scoreCut N ↔
      q.1 ∈ d.cacheStart prior cacheCut ∧
      ∀ i : Fin N, tapeNode i q ∉ d.bad prior locCut scoreCut i.val := by
  classical
  unfold FixedPredictorData.badRun
  simp only [mem_union,mem_inter_iff,mem_preimage,mem_compl_iff,mem_iUnion]
  constructor
  · intro h
    have hs : q.1 ∈ d.cacheStart prior cacheCut := by tauto
    refine ⟨hs,fun i hi => h (Or.inr ⟨hs,i,?_⟩)⟩
    simpa only [tapeFailure,dite_eq_left i.isLt,mem_preimage,Fin.eta] using hi
  · rintro ⟨hs,hq⟩ (hf | ⟨_,i,hi⟩)
    · exact hf hs
    · apply hq i
      simpa only [tapeFailure,dite_eq_left i.isLt,mem_preimage,Fin.eta] using hi

end SqrtDiffusion.Predictor.NovemberCausal
