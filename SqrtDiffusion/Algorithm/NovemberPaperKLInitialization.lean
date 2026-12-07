import SqrtDiffusion.Algorithm.NovemberPaperLiteralOutput
import SqrtDiffusion.Posterior.GaussianTranslationDensity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Forward KL initialization at the actual heat variance. The prior
may be singular. We retain its label while computing the joint KL, then
project out the label. All estimates are extended-real until finiteness
has been proved. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Channel

open SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

private def gaussianJointShift (a : ℝ) (p : V × V) : V × V :=
  (p.1,a • p.1+p.2)

private theorem measurable_gaussianJointShift (a : ℝ) :
    Measurable (gaussianJointShift (ι:=ι) a) := by
  unfold gaussianJointShift
  fun_prop

private def gaussianJointLog (a : ℝ) (p : V × V) : ℝ :=
  ⟪a • p.1,p.2⟫ - ‖a • p.1‖^2/2

private theorem measurable_gaussianJointLog (a : ℝ) :
    Measurable (gaussianJointLog (ι:=ι) a) := by
  unfold gaussianJointLog
  fun_prop

private theorem gaussianJoint_exponential_eq (a : ℝ) (p : V × V) :
    Real.exp (gaussianJointLog a p) = gaussianExponential 1 p.2 (a • p.1) := by
  simp [gaussianJointLog,gaussianExponential,real_inner_comm]

/-- Identifies the actual lifted translated law with a density over the
original product, before taking logarithms or projecting either coordinate. -/
private theorem map_gaussianJointShift_eq_density (π : Measure V) [IsProbabilityMeasure π] (a : ℝ) :
    (π.prod γ).map (gaussianJointShift a) =
      (π.prod γ).withDensity (fun p => ENNReal.ofReal (Real.exp (gaussianJointLog a p))) := by
  let f := gaussianJointShift (ι:=ι) a
  let r := fun p : V × V => ENNReal.ofReal (Real.exp (gaussianJointLog a p))
  have hf : Measurable f := measurable_gaussianJointShift a
  have hr : Measurable r := (measurable_gaussianJointLog a).exp.ennreal_ofReal
  change (π.prod γ).map f = (π.prod γ).withDensity r
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul _ hr hg]
  have h₁ := lintegral_prod (μ:=π) (ν:=γ) (fun p => g (f p)) (hg.comp hf).aemeasurable
  have h₂ := lintegral_prod (μ:=π) (ν:=γ) (fun p => (r*g) p) (hr.mul hg).aemeasurable
  rw [h₁,h₂]
  apply lintegral_congr
  intro x
  let q := fun y : V => g (x,y)
  have hq : Measurable q := hg.comp measurable_prodMk_left
  let v := fun z : V => a • x+z
  have hv : Measurable v := measurable_const.add measurable_id
  change (∫⁻ z, q (v z) ∂γ) = ∫⁻ z,r (x,z)*q z ∂γ
  rw [←lintegral_map hq hv]
  change (∫⁻ z, q z ∂((stdGaussian V).map (fun z => a • x+z))) = _
  rw [map_add_stdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianExponential; fun_prop) hq]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply,r,gaussianJoint_exponential_eq]

set_option maxHeartbeats 1800000 in
/-- Exact Gaussian shift KL on the joint labelled sample. This uses
genuine integrability of the log-likelihood; it cannot be discharged by
totalizing a divergent real integral. -/
private theorem klDiv_map_gaussianJointShift_eq (π : Measure V) [IsProbabilityMeasure π]
    (a : ℝ) (hI : Integrable (fun x : V => ‖x‖^2) π) :
    klDiv ((π.prod γ).map (gaussianJointShift a)) (π.prod γ) =
      ENNReal.ofReal ((a^2/2)*(∫ x : V, ‖x‖^2 ∂π)) := by
  let f := gaussianJointShift (ι:=ι) a
  let l := gaussianJointLog (ι:=ι) a
  let r := fun p : V × V => ENNReal.ofReal (Real.exp (l p))
  let Q := π.prod γ
  let P := Q.map f
  have hf : Measurable f := measurable_gaussianJointShift a
  have hl : Measurable l := measurable_gaussianJointLog a
  have hr : Measurable r := hl.exp.ennreal_ofReal
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have he : P = Q.withDensity r := map_gaussianJointShift_eq_density π a
  have hPQ : P ≪ Q := he ▸ withDensity_absolutelyContinuous Q r
  have hRN : (P.rnDeriv Q) =ᵐ[Q] r := he ▸ Measure.rnDeriv_withDensity Q hr
  have hLL : llr P Q =ᵐ[P] l := by
    filter_upwards [hPQ.ae_le hRN] with p hp
    rw [llr,hp,show (r p).toReal = Real.exp (l p) from ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.log_exp]
  let m := fun x : V => (a^2/2)*‖x‖^2
  let g := fun p : V × V => ⟪a • p.1,p.2⟫
  have hm : Integrable m π := hI.const_mul _
  have hmProd : Integrable (fun p : V × V => m p.1) Q := hm.comp_fst γ
  have hNorm : Integrable (fun x : V => ‖x‖) π := by
    apply ((integrable_const (1:ℝ)).add hI).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      change ‖x‖ ≤ 1+‖x‖^2
      nlinarith only [sq_nonneg (‖x‖-1)]
  have hγ : Integrable (fun z : V => ‖z‖) γ :=
    ((IsGaussian.memLp_two_id (μ:=γ)).integrable (by norm_num)).norm
  have hg : Integrable g Q := by
    apply ((hNorm.const_mul |a|).mul_prod hγ).mono' (by dsimp only [g]; fun_prop)
    exact Filter.Eventually.of_forall fun p => by
      dsimp only [g]
      rw [Real.norm_eq_abs]
      simpa only [norm_smul,Real.norm_eq_abs] using abs_real_inner_le_norm (a • p.1) p.2
  have hcomp (p : V × V) : l (f p) = m p.1+g p := by
    simp only [l,f,gaussianJointLog,gaussianJointShift,inner_add_right,real_inner_self_eq_norm_sq,
      m,g,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hCompI : Integrable (l ∘ f) Q := by
    have h : Integrable (fun p : V × V => m p.1+g p) Q := hmProd.add hg
    exact h.congr (Filter.Eventually.of_forall (fun p => (hcomp p).symm))
  have hlI : Integrable l P :=
    (integrable_map_measure hl.aestronglyMeasurable hf.aemeasurable).2 hCompI
  have hInt : Integrable (llr P Q) P := hlI.congr hLL.symm
  have hIg : (∫ p, g p ∂Q) = 0 := by
    change (∫ p, g p ∂π.prod γ) = 0
    rw [integral_prod _ hg]
    have hrow (x : V) : (∫ y : V, g (x,y) ∂γ) = 0 :=
      integral_strongDual_stdGaussian (innerSL ℝ (a • x))
    simp only [hrow,integral_zero]
  have hIm : (∫ p : V × V, m p.1 ∂Q) = (a^2/2)*(∫ x : V,‖x‖^2 ∂π) := by
    change (∫ p : V × V, m p.1 ∂π.prod γ) = _
    rw [integral_prod _ hmProd]
    simp only [integral_const,probReal_univ,one_smul,m,integral_const_mul]
  change klDiv P Q = _
  rw [klDiv_of_ac_of_integrable hPQ hInt, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hLL]
  change ENNReal.ofReal (∫ p,l p ∂Q.map f) = _
  rw [integral_map hf.aemeasurable hl.aestronglyMeasurable]
  simp_rw [hcomp]
  rw [integral_add hmProd hg,hIm,hIg,add_zero]

/-- Forward KL of the actual normalized convolution versus a standard
Gaussian, with no absolute-continuity assumption on the input law. -/
theorem klDiv_scaledOutput_stdGaussian_le_secondMoment (π : Measure V)
    [IsProbabilityMeasure π] (a : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D) :
    klDiv (scaledOutput π a) γ ≤ ENNReal.ofReal (a^2*D/2) := by
  have hN : 0 ≤ᵐ[π] (fun x : V => ‖x‖^2) := Filter.Eventually.of_forall (fun x => sq_nonneg ‖x‖)
  have hi : Integrable (fun x : V => ‖x‖^2) π :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hN).mp
      (ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top))
  have hM : (∫ x : V,‖x‖^2 ∂π) ≤ D := (ENNReal.ofReal_le_ofReal_iff hD).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hi hN]
    exact hm)
  let Q := π.prod γ
  let P := Q.map (gaussianJointShift a)
  have hf : Measurable (gaussianJointShift (ι:=ι) a) := measurable_gaussianJointShift a
  let : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hP : P.map Prod.snd = scaledOutput π a := by
    rw [show P = Q.map (gaussianJointShift a) from rfl,Measure.map_map measurable_snd hf]
    rfl
  have hQ : Q.map Prod.snd = γ := Measure.snd_prod
  have h := klDiv_map_le P Q measurable_snd
  rw [hP,hQ,show klDiv P Q = _ from klDiv_map_gaussianJointShift_eq π a hi] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg a)]

end SqrtDiffusion.Channel

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

open SqrtDiffusion.Algorithm.V3Sampler
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian V

/-- The Gaussian of variance T in the literal heat convention of the
sampler, not its normalized version. -/
theorem gaussianVarianceTarget_dirac_zero (T : ℝ) :
    gaussianVarianceTarget (Measure.dirac (0:V)) T = (stdGaussian V).map (fun z => Real.sqrt T • z) := by
  rw [gaussianVarianceTarget,Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  congr 1
  funext z
  simp

/-- Physical clock and heat-variance notations describe the same
convolution law for arbitrary priors. -/
theorem physicalOutputLaw_eq_gaussianVarianceTarget (π : Measure V) (u : ℝ) :
    Oracle.physicalOutputLaw π u = gaussianVarianceTarget π (Oracle.noiseVariance u) := by
  rw [Oracle.physicalOutputLaw_eq_gaussian_convolution, gaussianVarianceTarget, Oracle.noiseScale_eq_sqrt]

/-- Both descriptions of the same forward initialization KL: the
physical Gaussian initialized from zero and its normalized standard
Gaussian. The physical change of variables is invertible. -/
theorem klDiv_physicalOutput_vs_zeroHeat_eq_normalized
    (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) :
    klDiv (Oracle.physicalOutputLaw π u) (gaussianVarianceTarget (Measure.dirac (0:V))
      (Oracle.noiseVariance u)) = klDiv (Channel.outputLaw π u) γ := by
  let e := Oracle.physicalScaleEquiv (ι:=ι) u
  rw [gaussianVarianceTarget_dirac_zero, ← Oracle.noiseScale_eq_sqrt,Oracle.physicalOutputLaw]
  change klDiv ((Channel.outputLaw π u).map e) ((stdGaussian V).map e) = _
  apply le_antisymm
  · exact klDiv_map_le _ _ e.measurable
  · have h := klDiv_map_le ((Channel.outputLaw π u).map e) ((stdGaussian V).map e) e.symm.measurable
    simpa only [MeasurableEquiv.map_symm_map] using h

/-- At any physical heat variance, projection of the lifted likelihood
gives D/(2T), with forward orientation and no finite-KL assumption. -/
theorem klDiv_physicalOutput_vs_zeroHeat_le
    (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D) :
    klDiv (Oracle.physicalOutputLaw π u) (gaussianVarianceTarget (Measure.dirac (0:V))
      (Oracle.noiseVariance u)) ≤ ENNReal.ofReal (D/(2*Oracle.noiseVariance u)) := by
  rw [klDiv_physicalOutput_vs_zeroHeat_eq_normalized]
  have h := Channel.klDiv_scaledOutput_stdGaussian_le_secondMoment π (Real.exp u) hD hm
  change klDiv (Channel.outputLaw π u) γ ≤ _ at h
  refine h.trans_eq ?_
  have hm : (Real.exp u)^2*Oracle.noiseVariance u=1 := by
    rw [← Oracle.noiseScale_sq,← mul_pow,mul_comm,Oracle.noiseScale_mul_exp,one_pow]
  have hp : 0 < Oracle.noiseVariance u := Real.exp_pos _
  congr 1
  apply (eq_div_iff (by positivity : 2*Oracle.noiseVariance u ≠ 0)).2
  nlinarith only [congrArg (fun z : ℝ => D*z) hm]

namespace PaperPhysicalInput
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Literal starting heat variance used by both the physical sampler and
the normalized law, i.e. C_T=1 from the existing theorem. -/
theorem initial_noiseVariance_eq : Oracle.noiseVariance X.a = (d:ℝ)/X.ξ^2 := by
  change Real.exp (-2*(-(1/2:ℝ)*Real.log ((d:ℝ)/X.ξ^2))) = _
  have hd : 0 < (d:ℝ) := zero_lt_one.trans_le X.hAmbient
  have hξ := X.xiPos
  rw [show (-2:ℝ)*(-(1/2:ℝ)*Real.log ((d:ℝ)/X.ξ^2)) = Real.log ((d:ℝ)/X.ξ^2) by ring,
    Real.exp_log (by positivity)]

/-- The actual physical heat initializer `N(0,(d/ξ²)I)` has forward KL
at most ξ²/2. The extended-valued statement rules out infinite KL. -/
theorem physical_initial_KL_le (π : Measure E) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ)) :
    klDiv (Oracle.physicalOutputLaw π X.a)
      (gaussianVarianceTarget (Measure.dirac (0:E)) ((d:ℝ)/X.ξ^2)) ≤ ENNReal.ofReal (X.ξ^2/2) := by
  have h := klDiv_physicalOutput_vs_zeroHeat_le π X.a (Nat.cast_nonneg d) hm
  rw [X.initial_noiseVariance_eq] at h
  have hd : 0 < (d:ℝ) := zero_lt_one.trans_le X.hAmbient
  have hx := X.xiPos
  refine h.trans_eq ?_
  congr 1
  field_simp [hd.ne',hx.ne']

/-- The equivalent forward bound written as a heat-flow endpoint at T. -/
theorem heat_initial_KL_le (π : Measure E) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ)) :
    klDiv (gaussianVarianceTarget π ((d:ℝ)/X.ξ^2))
      (gaussianVarianceTarget (Measure.dirac (0:E)) ((d:ℝ)/X.ξ^2)) ≤ ENNReal.ofReal (X.ξ^2/2) := by
  have h := X.physical_initial_KL_le π hm
  simpa only [physicalOutputLaw_eq_gaussianVarianceTarget, X.initial_noiseVariance_eq] using h

/-- The normalized initializer needs exactly the same forward KL reserve. -/
theorem normalized_initial_KL_le (π : Measure E) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ)) :
    klDiv (Channel.outputLaw π X.a) (stdGaussian E) ≤ ENNReal.ofReal (X.ξ^2/2) := by
  rw [←klDiv_physicalOutput_vs_zeroHeat_eq_normalized π X.a, X.initial_noiseVariance_eq]
  exact X.physical_initial_KL_le π hm

/-- Explicit finite guard and the optional real-valued inequality. -/
theorem physical_initial_KL_finite (π : Measure E) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ)) :
    let D := klDiv (Oracle.physicalOutputLaw π X.a)
      (gaussianVarianceTarget (Measure.dirac (0:E)) ((d:ℝ)/X.ξ^2))
    D ≠ ∞ ∧ D.toReal ≤ X.ξ^2/2 := by
  intro D
  have h : D ≤ ENNReal.ofReal (X.ξ^2/2) := X.physical_initial_KL_le π hm
  exact ⟨ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top), ENNReal.toReal_le_of_le_ofReal (by positivity) h⟩

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
