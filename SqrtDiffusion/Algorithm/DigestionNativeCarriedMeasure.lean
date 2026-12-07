import SqrtDiffusion.Algorithm.DigestionNativeAllAddressReady

/-! The carried good event in the native source and terminal proofs is
Borel under precisely the selected Picard margins. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local instance nativeCarriedMeasureAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by unfold Allowed; infer_instance

set_option maxHeartbeats 1000000 in
theorem Parameters.nativeCarriedGood_all_measurable (p : Parameters) (d : ℕ) (g : p.GridSetup d)
    (prior : Measure V[d]) [IsProbabilityMeasure prior]
    (score : ℝ → V[d] → V[d]) (hScore : Measurable (Function.uncurry score))
    {Dprior conf L₀ bLog Csp cPic : ℝ}
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (P : SelectedMargins.PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
      (1/512) bLog Csp)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀)
    (hlog : Real.log (2+4*(p.config d).D) ≤ bLog*(Csp*(conf*L₀)))
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*(32*(16+1))+22) ≤ Csp)
    (hStep : (conf*L₀)*(4*(p.config d).sigma) = P.step)
    (hm : 0 < (p.config d).m) (hr : 2*(p.config d).r^2 ≤ (p.config d).m) :
    let c := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let L₁ := conf*L₀
    let ell := Csp*L₁
    let KPic := Nat.ceil (cPic*L₁)
    let Good := c.nativeCarriedGood (N := N) (J := J) hm hr prior score
      (4*c.D) (16+1) (32*(16+1)) (1/16) (P.amp*ell) ell KPic
    (∀ s j, MeasurableSet (Good s j)) ∧
      (∀ s j, MeasurableSet (closeGoodAdmissible Good s j)) := by
  intro c N J L₁ ell KPic Good
  have hR (s : Site N) (j : Level J) :
      MeasurableSet (candidateRetainedSet prior c.a c.b (4*c.D) (16+1)
        (32*(16+1)) c.sigma (1/16) (P.amp*ell) ell KPic s j) := by
    by_cases hj : Allowed N J s.val j.val
    · have hL1 : 0 ≤ L₁ := mul_nonneg (zero_le_one.trans hconf) (zero_le_one.trans hL₀)
      have hD : 1 ≤ 4*c.D := by
        have H : 1 ≤ c.D := g.dimension
        linarith only [H]
      obtain ⟨hh,hL,hLD,hStep₁,hStepD,_⟩ := p.proof_grid_overlay d g hL1 j
      have H := (confidence_source_retained_nominal prior (uniformClock c.a c.b s)
        (c.stepAt N j) (1/16) L₀ conf KPic
        (memLp_prior_of_nn_moment prior hMom) P hh (by norm_num) le_rfl hL hLD hD
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hconf hL₀ (hStep₁.trans hStep) (hStepD.trans hStep.le) hlog
        (show 0 ≤ (32*(16+1):ℝ) by norm_num)
        (show (32*(16+1):ℝ) ≤ (32*(16+1))*conf by nlinarith only [hconf]) hsp).1
      simpa only [candidateRetainedSet,ite_eq_left hj,candidateSourceSet,c,N,ell,L₁,
        ProgramConfig.stepAt,ProgramConfig.hf] using H
    · simp only [candidateRetainedSet,ite_eq_right hj,candidateSourceSet]
      exact measurableSet_picardSourceStartingSet prior _ _ _
  have hGood (s : Site N) (j : Level J) : MeasurableSet (Good s j) :=
    c.nativeCarriedGood_measurable hm hr prior score hScore _ _ _ _ _ _ _ hR s j
  exact ⟨hGood,measurableSet_closeGoodAdmissible Good hGood⟩

end SqrtDiffusion.Algorithm.Digestion
