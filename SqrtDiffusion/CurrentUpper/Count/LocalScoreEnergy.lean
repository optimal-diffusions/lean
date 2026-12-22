import SqrtDiffusion.Algorithm.NovemberGridLocalScoreClock
import SqrtDiffusion.Algorithm.V3SamplerTransition
import SqrtDiffusion.Diffusion.WeakDriftEnergy

/-! The actual local exact-path squared score energy is the interior-time conditional rowScore. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem local_exact_score_energy_eq_rowScore (prior : Measure X) [IsProbabilityMeasure prior]
    {D eta s h b : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0≤eta) (hh : 0≤h) (hb : s+h≤b)
    (mLearn : ℝ → X → X) (hLearn : Measurable (Function.uncurry mLearn)) (z : X) :
    (∫⁻w,pathDriftEnergy (fun t y => mLearn (s+t) y)
      (fun t y => Channel.posteriorMean prior (s+t) y) w
      ∂localExactScoreLaw (s:=s) prior hD hm heta hh z)=
      rowScore (panelTrAll prior hD hm heta b) (posteriorScoreError prior mLearn) s (s+h) z := by
  let P:=localExactScoreLaw (s:=s) prior hD hm heta hh z
  let phi:=posteriorScoreError prior mLearn
  have mPhi : Measurable phi:=measurable_posteriorScoreError prior hLearn
  let geo : ℝ × VectorPath 0 h (Fin d) → ℝ × X:=fun p => (s+p.1,forcingExtension hh p.2 p.1)
  have mg : Measurable geo:=(measurable_const.add measurable_fst).prodMk (measurable_forcingExtension_eval hh)
  let F : ℝ × VectorPath 0 h (Fin d) → ℝ≥0∞:=fun p => phi (geo p)
  have mF : Measurable F:=mPhi.comp mg
  have hEnergy (w : VectorPath 0 h (Fin d)) :
      pathDriftEnergy (fun t y => mLearn (s+t) y) (fun t y => Channel.posteriorMean prior (s+t) y) w=
        ∫⁻t in Icc (0:ℝ) h,F (t,w) := by
    unfold pathDriftEnergy
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [intervalZero,ht,dite_true,F,geo,forcingExtension_of_mem hh w ht,phi,posteriorScoreError]
  have mEv t : Measurable (fun w : VectorPath 0 h (Fin d) => forcingExtension hh w t):=
    (measurable_forcingExtension_eval hh).comp (measurable_const.prodMk measurable_id)
  calc
    _=∫⁻w,(∫⁻t in Icc (0:ℝ) h,F (t,w)) ∂P:=lintegral_congr hEnergy
    _=∫⁻p,F p ∂(volume.restrict (Icc (0:ℝ) h)).prod P:=
      (lintegral_prod_symm F mF.aemeasurable).symm
    _=∫⁻t in Icc (0:ℝ) h,∫⁻w,F (t,w) ∂P:=lintegral_prod F mF.aemeasurable
    _=∫⁻t in Icc (0:ℝ) h,∫⁻y,phi (s+t,y) ∂P.map (fun w => forcingExtension hh w t):=by
      apply lintegral_congr
      intro t
      exact (lintegral_map (f:=fun y => phi (s+t,y))
        (mPhi.comp (measurable_const.prodMk measurable_id)) (mEv t)).symm
    _=_:=localExactScoreLaw_mse_eq_rowScore prior hD hm heta hh hb z mPhi

end SqrtDiffusion.CurrentUpper.Count
