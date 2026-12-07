import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLBayes
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferGaussian
import Mathlib.MeasureTheory.Measure.Tilted

/-! The true heat row is the exact-score Gaussian tilted by the same
unnormalised log ratio differentiated in the F.2 proof; no unidentified
additive function of the cold sample enters. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation.CCDR
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem heatPairVariance_pos {v u : ℝ} (hvu : v<u) : 0<pairVariance v u := by
  let Δ := heatDelta v u
  let t := Oracle.noiseVariance u
  have hΔ : 0<Δ := heatDelta_pos_of_clock hvu
  have ht : 0<t := Real.exp_pos _
  change 0<Δ*t/(Δ+t)
  positivity

def heatGaussianConstant (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹^Fintype.card (Fin d) * Channel.gaussianConstant (Fin d)

theorem heatGaussianConstant_pos (d : ℕ) {t : ℝ} (ht : 0<t) : 0<heatGaussianConstant d t :=
  mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)) _) Channel.gaussianConstant_pos

theorem log_physical_affineGaussian (m x : V) {t : ℝ} (ht : 0<t) :
    Real.log (Oracle.affineGaussianDensity (Real.sqrt t) m x) =
    Real.log (heatGaussianConstant d t) - (2*t)⁻¹*‖x-m‖^2 := by
  change Real.log (heatGaussianConstant d t*Real.exp _) = _
  rw [Real.log_mul (heatGaussianConstant_pos d ht).ne' (Real.exp_pos _).ne',Real.log_exp,
    norm_smul,Real.norm_eq_abs, mul_pow,sq_abs,inv_pow,Real.sq_sqrt ht.le]
  ring

def heatLogScale (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) (y : V) : ℝ :=
  Real.log (heatGaussianConstant d (heatDelta v u)) -
    Real.log (Oracle.physicalOutputDensity π v y) - Real.log (heatGaussianConstant d (pairVariance v u))

theorem heatBayesDensity_gaussian_ratio (π : Measure V) [IsProbabilityMeasure π] {v u : ℝ}
    (hvu : v<u) (y x : V) :
    heatBayesDensity π v u y x =
        Oracle.affineGaussianDensity (Real.sqrt (pairVariance v u)) (idealProposalCenter π v u y) x *
          Real.exp (unnormalizedHeatLogRatio π v u y x + heatLogScale π v u y) := by
  let Δ := heatDelta v u
  let τ := pairVariance v u
  let g := idealProposalCenter π v u y
  have hΔ : 0<Δ := heatDelta_pos_of_clock hvu
  have hτ : 0<τ := heatPairVariance_pos hvu
  have hGΔ := Oracle.affineGaussianDensity_pos (Real.sqrt Δ) (Real.sqrt_pos.mpr hΔ) x y
  have hGτ := Oracle.affineGaussianDensity_pos (Real.sqrt τ) (Real.sqrt_pos.mpr hτ) g x
  have hp := Oracle.physicalOutputDensity_pos π u x
  have hq := Oracle.physicalOutputDensity_pos π v y
  have hbayes : 0<heatBayesDensity π v u y x := div_pos (mul_pos hp hGΔ) hq
  have hlog : Real.log (heatBayesDensity π v u y x) = Real.log (Oracle.affineGaussianDensity (Real.sqrt τ) g x) +
      (unnormalizedHeatLogRatio π v u y x+heatLogScale π v u y) := by
    rw [heatBayesDensity,heatJointDensity,Real.log_div (mul_pos hp hGΔ).ne' hq.ne',
      Real.log_mul hp.ne' hGΔ.ne',log_physical_affineGaussian x y hΔ,log_physical_affineGaussian g x hτ]
    rw [norm_sub_rev y x]
    simp only [unnormalizedHeatLogRatio,heatLogScale,Δ,τ,g]
    ring
  calc
    _ = Real.exp (Real.log (heatBayesDensity π v u y x)) := (Real.exp_log hbayes).symm
    _ = _ := by rw [hlog,Real.exp_add,Real.exp_log hGτ]

theorem explicitHeatBayesKernel_over_proposal (π : Measure V) [IsProbabilityMeasure π]
    {v u : ℝ} (hvu : v<u) (y : V) :
    explicitHeatBayesKernel π v u y =
      (forsGaussian (idealProposalCenter π v u y) (pairVariance v u)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (unnormalizedHeatLogRatio π v u y x+heatLogScale π v u y))) := by
  let τ := pairVariance v u
  let g := idealProposalCenter π v u y
  let h := unnormalizedHeatLogRatio π v u y
  let c := heatLogScale π v u y
  let q := fun x : V => Oracle.affineGaussianDensity (Real.sqrt τ) g x
  have hτ : 0<τ := heatPairVariance_pos hvu
  have hq : Measurable q := by unfold q Oracle.affineGaussianDensity; fun_prop
  have hh : Measurable h := by
    unfold h unnormalizedHeatLogRatio
    apply ((measurable_physicalDensity_at π u).log.sub _) |>.add <;> fun_prop
  have he : Measurable (fun x : V => ENNReal.ofReal (Real.exp (h x + c))) := (hh.add measurable_const).exp.ennreal_ofReal
  change explicitHeatBayesKernel π v u y = (forsGaussian g τ).withDensity _
  rw [explicitHeatBayesKernel_apply,forsGaussian, Oracle.gaussian_affine_eq_withDensity _ (Real.sqrt_pos.mpr hτ),
    ←withDensity_mul _ hq.ennreal_ofReal he]
  congr 1
  funext x
  change ENNReal.ofReal (heatBayesDensity π v u y x) = ENNReal.ofReal (q x)*ENNReal.ofReal (Real.exp (h x+c))
  rw [←ENNReal.ofReal_mul (Oracle.affineGaussianDensity_pos _ (Real.sqrt_pos.mpr hτ) g x).le,
    heatBayesDensity_gaussian_ratio π hvu]

/-- If a normalized law has density exp(f+c), its base tilt by f is that
law; normalization and exp-integrability follow from unit mass. -/
theorem normalized_exp_density_eq_tilted {E : Type*} [MeasurableSpace E]
    (P Q : Measure E) [IsProbabilityMeasure P] (f : E → ℝ) (c : ℝ) (hf : Measurable f)
    (h : P = Q.withDensity (fun x => ENNReal.ofReal (Real.exp (f x+c)))) :
    P = Q.tilted f := by
  let g := fun x => Real.exp (f x+c)
  have hg : Measurable g := (hf.add measurable_const).exp
  have h0 : ∀ᵐ x ∂Q, 0≤g x := .of_forall fun x => (Real.exp_pos _).le
  have hmass : ∫⁻ x, ENNReal.ofReal (g x) ∂Q = 1 := by
    have hm := congrArg (fun m : Measure E => m univ) h
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
    exact hm.symm
  have hi := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable h0).mp
    (hmass ▸ (ENNReal.one_ne_top : (1:ℝ≥0∞) ≠ ∞))
  have hOne : ∫ x,g x ∂Q=1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0] at hmass
    have h' := congrArg ENNReal.toReal hmass
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae h0),ENNReal.toReal_one] using h'
  have hp (x : E) : Real.exp (f x) = (Real.exp c)⁻¹*g x := by
    simp only [g,Real.exp_add]
    field_simp
  have hZ : ∫ x, Real.exp (f x) ∂Q = (Real.exp c)⁻¹ := by
    simp_rw [hp]
    rw [integral_const_mul,hOne,mul_one]
  rw [h,Measure.tilted,hZ]
  congr 1
  funext x
  rw [div_inv_eq_mul,Real.exp_add]

theorem heatBridge_condKernel_eq_tilted_proposal (π : Measure V) [IsProbabilityMeasure π]
    {v u : ℝ} (hvu : v<u) :
    ∀ᵐ y ∂Oracle.physicalOutputLaw π v, (heatBridgeJoint π v u).condKernel y =
      (forsGaussian (idealProposalCenter π v u y) (pairVariance v u)).tilted
        (unnormalizedHeatLogRatio π v u y) := by
  filter_upwards [heatBridge_condKernel_eq_explicit π hvu] with y hy
  have hh : Measurable (unnormalizedHeatLogRatio π v u y) := by
    unfold unnormalizedHeatLogRatio
    apply ((measurable_physicalDensity_at π u).log.sub _) |>.add <;> fun_prop
  exact normalized_exp_density_eq_tilted _ _ _ (heatLogScale π v u y) hh
    (hy.trans (explicitHeatBayesKernel_over_proposal π hvu y))

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
