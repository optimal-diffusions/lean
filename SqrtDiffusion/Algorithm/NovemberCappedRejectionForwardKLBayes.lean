import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLHeatChain
import SqrtDiffusion.Algorithm.NovemberFORSHeatRatioCalculus
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferKernel
import SqrtDiffusion.Oracle.AffineGaussianDensity
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Explicit true conditional Gaussian heat row, both as an elementary
Lebesgue density and as the regular conditional law in the actual physical
pair joint. The proof uses positivity of the physical hot density and
accounts for its normalizing denominator. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

local instance heatBayesPhysicalMarginalProbability (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) :
    IsProbabilityMeasure (Oracle.physicalOutputLaw π u) := by
  unfold Oracle.physicalOutputLaw
  exact Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable |>.mpr inferInstance

set_option maxHeartbeats 2000000 in
theorem measurable_physicalDensity_at (π : Measure V) [IsFiniteMeasure π] (u : ℝ) :
    Measurable (Oracle.physicalOutputDensity π u) := by
  unfold Oracle.physicalOutputDensity
  have h : Measurable (fun x : V => (u,(Oracle.noiseScale u)⁻¹ • x)) :=
    measurable_const.prodMk (measurable_const_smul _)
  let c := (Oracle.noiseScale u)⁻¹ ^ Fintype.card (Fin d)
  change Measurable (fun x : V => c * Channel.outputDensity π u ((Oracle.noiseScale u)⁻¹ • x))
  exact Measurable.const_mul ((Channel.measurable_outputDensity π).comp h) c

def heatJointDensity (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) (y x : V) : ℝ :=
  Oracle.physicalOutputDensity π u x * Oracle.affineGaussianDensity (Real.sqrt (heatDelta v u)) x y

def heatBayesDensity (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) (y x : V) : ℝ :=
  heatJointDensity π v u y x / Oracle.physicalOutputDensity π v y

theorem heatDelta_pos_of_clock {v u : ℝ} (hvu : v < u) : 0 < heatDelta v u := by
  unfold heatDelta Oracle.noiseVariance
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hvu]))

theorem measurable_heatJointDensity (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) :
    Measurable (Function.uncurry (heatJointDensity π v u)) := by
  change Measurable (fun p : V × V => Oracle.physicalOutputDensity π u p.2 *
    Oracle.affineGaussianDensity (Real.sqrt (heatDelta v u)) p.2 p.1)
  apply ((measurable_physicalDensity_at π u).comp measurable_snd).mul
  unfold Oracle.affineGaussianDensity
  fun_prop

theorem measurable_heatBayesDensity (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) :
    Measurable (Function.uncurry (heatBayesDensity π v u)) :=
  (measurable_heatJointDensity π v u).div ((measurable_physicalDensity_at π v).comp measurable_fst)

theorem heatBridgeJoint_density (π : Measure V) [IsProbabilityMeasure π] {v u : ℝ} (hvu : v<u) :
    heatBridgeJoint π v u = ((volume : Measure V).prod volume).withDensity
      (fun p => ENNReal.ofReal (heatJointDensity π v u p.1 p.2)) := by
  let σ := Real.sqrt (heatDelta v u)
  have hσ : 0<σ := Real.sqrt_pos.mpr (heatDelta_pos_of_clock hvu)
  let ρ := Oracle.physicalOutputDensity π u
  let ϕ : V → V → ℝ := Oracle.affineGaussianDensity σ
  have hmρ : Measurable ρ := measurable_physicalDensity_at π u
  have hmϕ : Measurable (Function.uncurry ϕ) := by unfold ϕ Oracle.affineGaussianDensity; fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  have F : Measurable (fun p : V × V => f (p.1+σ • p.2,p.1)) :=
    hf.comp ((measurable_fst.add ((measurable_const_smul _).comp measurable_snd)).prodMk measurable_fst)
  have gsec (x : V) :
      ∫⁻ w, f (x+σ • w,x) ∂stdGaussian V = ∫⁻ y, ENNReal.ofReal (ϕ x y) * f (y,x) := by
    have hfm : Measurable (fun y : V => f (y,x)) := hf.comp (measurable_id.prodMk measurable_const)
    have ha : Measurable (fun w : V => x+σ • w) := measurable_const.add (measurable_const_smul _)
    change ∫⁻ w, (fun y : V => f (y,x)) (x+σ • w) ∂stdGaussian V = _
    rw [←lintegral_map hfm ha,Oracle.gaussian_affine_eq_withDensity σ hσ,
      lintegral_withDensity_eq_lintegral_mul _ (hmϕ.of_uncurry_left.ennreal_ofReal) hfm]
    rfl
  have hleft : ∫⁻ p, f p ∂heatBridgeJoint π v u =
      ∫⁻ x, ENNReal.ofReal (ρ x) * (∫⁻ y, ENNReal.ofReal (ϕ x y) * f (y,x)) := by
    rw [heatBridgeJoint,lintegral_map hf (by fun_prop)]
    change ∫⁻ p : V × V, f (p.1+σ • p.2,p.1) ∂(Oracle.physicalOutputLaw π u).prod (stdGaussian V) = _
    rw [lintegral_prod _ F.aemeasurable]
    simp_rw [gsec]
    have hmInt : Measurable (fun x : V => ∫⁻ y, ENNReal.ofReal (ϕ x y) * f (y,x)) :=
      ((hmϕ.ennreal_ofReal).mul (hf.comp measurable_swap)).lintegral_prod_right'
    rw [Oracle.physicalOutputLaw_eq_withDensity,lintegral_withDensity_eq_lintegral_mul _ hmρ.ennreal_ofReal hmInt]
    rfl
  have hd : Measurable (fun p : V × V => ENNReal.ofReal (heatJointDensity π v u p.1 p.2)) :=
    (measurable_heatJointDensity π v u).ennreal_ofReal
  rw [hleft,lintegral_withDensity_eq_lintegral_mul _ hd hf,lintegral_prod_symm _ (hd.mul hf).aemeasurable]
  apply lintegral_congr
  intro x
  have hz : Measurable (fun y : V => ENNReal.ofReal (ϕ x y)*f (y,x)) :=
    (hmϕ.of_uncurry_left.ennreal_ofReal).mul (hf.comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_const_mul (ENNReal.ofReal (ρ x)) hz]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (ρ x) * (ENNReal.ofReal (ϕ x y) * f (y,x)) =
    ENNReal.ofReal (ρ x*ϕ x y)*f (y,x)
  rw [ENNReal.ofReal_mul (Oracle.physicalOutputDensity_pos π u x).le,mul_assoc]

def explicitHeatBayesKernel (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) : Kernel V V :=
  (Kernel.const V volume).withDensity (fun y x => ENNReal.ofReal (heatBayesDensity π v u y x))

instance (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) :
    IsSFiniteKernel (explicitHeatBayesKernel π v u) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

theorem explicitHeatBayesKernel_apply (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) (y : V) :
    explicitHeatBayesKernel π v u y = (volume : Measure V).withDensity (fun x =>
      ENNReal.ofReal (heatBayesDensity π v u y x)) := by
  unfold explicitHeatBayesKernel
  rw [Kernel.withDensity_apply _ (measurable_heatBayesDensity π v u).ennreal_ofReal, Kernel.const_apply]

theorem heatBridgeJoint_explicit_bayes (π : Measure V) [IsProbabilityMeasure π] {v u : ℝ} (hvu : v<u) :
    (Oracle.physicalOutputLaw π v) ⊗ₘ explicitHeatBayesKernel π v u = heatBridgeJoint π v u := by
  have hsf : IsSFiniteKernel (explicitHeatBayesKernel π v u) := inferInstance
  unfold explicitHeatBayesKernel at hsf ⊢
  rw [Oracle.physicalOutputLaw_eq_withDensity,
    Measure.withDensity_compProd_withDensity (measurable_physicalDensity_at π v).ennreal_ofReal
      (measurable_heatBayesDensity π v u).ennreal_ofReal,Measure.compProd_const,
    heatBridgeJoint_density π hvu]
  congr 1
  funext p
  rw [←ENNReal.ofReal_mul (Oracle.physicalOutputDensity_pos π v p.1).le]
  congr 1
  unfold heatBayesDensity
  field_simp [(Oracle.physicalOutputDensity_pos π v p.1).ne']


/-- A version of the explicit ratio of densities agrees almost everywhere
with the true reverse transition. Only a null set of hotter observations
can even require completing it to a Markov kernel. -/
theorem heatBridge_condKernel_eq_explicit (π : Measure V) [IsProbabilityMeasure π]
    {v u : ℝ} (hvu : v<u) :
    (heatBridgeJoint π v u).condKernel =ᵐ[Oracle.physicalOutputLaw π v]
      (explicitHeatBayesKernel π v u : Kernel V V) := by
  classical
  let J := heatBridgeJoint π v u
  let μ := Oracle.physicalOutputLaw π v
  let K := explicitHeatBayesKernel π v u
  have hJ : J.fst = μ := heatBridgeJoint_fst π hvu.le
  have hP : μ ⊗ₘ K = J := heatBridgeJoint_explicit_bayes π hvu
  have hb : J=J.fst ⊗ₘ K := by rw [hJ,hP]
  let s := {y : V | K y univ = 1}
  have hs : MeasurableSet s := K.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  have hg := eq_condKernel_of_measure_eq_compProd' K hb MeasurableSet.univ
  have hgood : ∀ᵐ y ∂μ, y ∈ s := by
    rw [←hJ]
    filter_upwards [hg] with y hy
    exact hy.trans (measure_univ)
  let fixed := Kernel.piecewise hs K Kernel.id
  let _ : IsMarkovKernel fixed := ⟨fun y => ⟨by
    change Kernel.piecewise hs K Kernel.id y univ=1
    rw [Kernel.piecewise_apply']; split_ifs with hy
    · exact hy
    · exact measure_univ⟩⟩
  have he : fixed =ᵐ[μ] K := hgood.mono (fun y hy => by
    change Kernel.piecewise hs K Kernel.id y=K y
    rw [Kernel.piecewise_apply,ite_eq_left hy])
  have hh : J=J.fst ⊗ₘ fixed := by rw [hJ,Measure.compProd_congr he,hP]
  have h := eq_condKernel_of_measure_eq_compProd fixed hh
  rw [hJ] at h
  filter_upwards [h,he] with y hy hg
  exact hy.symm.trans hg

theorem heatRowKL_eq_integral_true_bayes (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    {v u : ℝ} (hvu : v<u) :
    heatRowKL π score hs (v,u) = ∫⁻ y, klDiv
      ((volume : Measure V).withDensity (fun x => ENNReal.ofReal (heatBayesDensity π v u y x)))
      (uncutPhysicalFORSRow score (v,u) y) ∂Oracle.physicalOutputLaw π v := by
  let J := heatBridgeJoint π v u
  let Q := uncutPhysicalFORSKernel score hs (v,u)
  have h : (Oracle.physicalOutputLaw π v) ⊗ₘ J.condKernel = J := by
    rw [←show J.fst=Oracle.physicalOutputLaw π v from heatBridgeJoint_fst π hvu.le]
    exact Measure.disintegrate _ _
  change klDiv J (_ ⊗ₘ Q) = _
  rw [←h, Simulation.CCDR.fors_kl_compProd_eq_lintegral_kl]
  apply lintegral_congr_ae
  filter_upwards [heatBridge_condKernel_eq_explicit π hvu] with y hy
  rw [show J.condKernel y=explicitHeatBayesKernel π v u y from hy,explicitHeatBayesKernel_apply]
  rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
