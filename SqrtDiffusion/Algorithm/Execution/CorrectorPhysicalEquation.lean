import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedGuideEquation
import SqrtDiffusion.Algorithm.Execution.CorrectorGuideDegenerate
import SqrtDiffusion.Diffusion.BrownianClockCausalSuffix
import SqrtDiffusion.Algorithm.Execution.CorrectorPhysicalNoise
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Diffusion

/-- Integrating-factor identity for a merely interval-integrable scalar forcing. -/
theorem damped_primitive_identity (eta tau : ℝ) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 tau) :
    Real.exp (-eta*tau) * (∫ u in 0..tau, g u) +
      eta * (∫ u in 0..tau, Real.exp (-eta*u) * (∫ v in 0..u, g v)) =
      ∫ u in 0..tau, Real.exp (-eta*u) * g u := by
  let a : ℝ → ℝ := fun u => Real.exp (-eta*u)
  let P : ℝ → ℝ := fun u => ∫ v in 0..u, g v
  have ha : ContDiff ℝ 1 a := by unfold a; fun_prop
  have hP := hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have H := ha.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hP
  have hd (u : ℝ) : deriv a u = -eta * a u := by
    simpa [a, mul_comm, Function.comp_def] using ((Real.hasDerivAt_exp (-eta*u)).comp u ((hasDerivAt_id u).const_mul (-eta))).deriv
  have hi : (∫ u in 0..tau, a u * deriv P u) = ∫ u in 0..tau, a u * g u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with u hu hmem
    rw [(hu (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).deriv]
  change (∫ u in 0..tau, a u * deriv P u) =
    a tau * P tau - a 0 * P 0 - ∫ u in 0..tau, deriv a u * P u at H
  rw [hi] at H
  simp_rw [hd, mul_assoc] at H
  rw [intervalIntegral.integral_const_mul] at H
  have hp0 : P 0 = 0 := by simp [P]
  rw [hp0, mul_zero, sub_zero] at H
  dsimp only [a, P] at H
  linarith

/-- Vector integrating factor with genuine local integrability, no continuous-forcing premise. -/
theorem damped_primitive_vector_identity {ι : Type*} [Fintype ι]
    (eta tau : ℝ) (g : ℝ → EuclideanSpace ℝ ι) (hg : LocallyIntegrable g volume) :
    Real.exp (-eta*tau) • (∫ u in 0..tau, g u) +
      eta • (∫ u in 0..tau, Real.exp (-eta*u) • (∫ v in 0..u, g v)) =
      ∫ u in 0..tau, Real.exp (-eta*u) • g u := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff').mpr (hg.integrableOn_isCompact isCompact_uIcc)
  have ha : Continuous (fun u : ℝ => Real.exp (-eta*u)) := by fun_prop
  have hp : Continuous (fun u : ℝ => ∫ v in 0..u, g v) :=
    intervalIntegral.continuous_primitive hi 0
  have hwa := (ha.smul hp).intervalIntegrable (μ := volume) 0 tau
  have hwg := (hi 0 tau).continuousOn_smul ha.continuousOn
  apply PiLp.ext
  intro i
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have he (u : ℝ) := L.intervalIntegral_comp_comm (hi 0 u)
  have hae := L.intervalIntegral_comp_comm hwa
  have hge := L.intervalIntegral_comp_comm hwg
  have H := damped_primitive_identity eta tau (fun u => g u i)
    ⟨L.integrable_comp (hi 0 tau).1, L.integrable_comp (hi 0 tau).2⟩
  change (∫ u in 0..tau, Real.exp (-eta*u) * (∫ v in 0..u, g v) i) =
    (∫ u in 0..tau, Real.exp (-eta*u) • (∫ v in 0..u, g v)) i at hae
  change (∫ u in 0..tau, Real.exp (-eta*u) * g u i) =
    (∫ u in 0..tau, Real.exp (-eta*u) • g u) i at hge
  have he' (u : ℝ) : (∫ v in 0..u, g v i) = (∫ v in 0..u, g v) i := he u
  simp_rw [he'] at H
  rw [hae, hge] at H
  exact H

/-- Deterministic Volterra transform for continuous paths with merely locally integrable drift.
The relation is required only on the actual physical interval. -/
theorem damped_volterra_identity {ι : Type*} [Fintype ι]
    (eta sigma h : ℝ) (heta : 0 < eta)
    (y w : ℝ → EuclideanSpace ℝ ι) (hw : Continuous w)
    (k : EuclideanSpace ℝ ι) (g : ℝ → EuclideanSpace ℝ ι) (hg : LocallyIntegrable g volume)
    (hrel : ∀ u ∈ Icc 0 h, y u = sigma • w u + k + ∫ v in 0..u, g v)
    (t : Icc 0 h) :
    Real.exp (-eta*(t:ℝ)) • y t + eta • (∫ u in 0..(t:ℝ), Real.exp (-eta*u) • y u) =
      sigma • (Real.exp (-eta*(t:ℝ)) • w t + eta •
        (∫ u in 0..(t:ℝ), Real.exp (-eta*u) • w u)) + k +
      ∫ u in 0..(t:ℝ), Real.exp (-eta*u) • g u := by
  let a : ℝ → ℝ := fun u => Real.exp (-eta*u)
  let P : ℝ → EuclideanSpace ℝ ι := fun u => ∫ v in 0..u, g v
  have ha : Continuous a := by unfold a; fun_prop
  have hi (b c : ℝ) : IntervalIntegrable g volume b c :=
    (intervalIntegrable_iff').mpr (hg.integrableOn_isCompact isCompact_uIcc)
  have hp : Continuous P := intervalIntegral.continuous_primitive hi 0
  have he : (∫ u in 0..(t:ℝ), a u • y u) =
      sigma • (∫ u in 0..(t:ℝ), a u • w u) + (∫ u in 0..(t:ℝ), a u) • k +
      ∫ u in 0..(t:ℝ), a u • P u := by
    calc
      _ = ∫ u in 0..(t:ℝ), sigma • (a u • w u) + a u • k + a u • P u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le t.property.1] at hu
        dsimp only
        rw [hrel u ⟨hu.1, hu.2.trans t.property.2⟩]
        dsimp only [P]
        module
      _ = _ := by
        have hw1 : IntervalIntegrable (fun u => sigma • (a u • w u)) volume 0 t :=
          ((ha.smul hw).const_smul sigma).intervalIntegrable 0 t
        have hk1 : IntervalIntegrable (fun u => a u • k) volume 0 t :=
          (ha.smul continuous_const).intervalIntegrable 0 t
        have hp1 : IntervalIntegrable (fun u => a u • P u) volume 0 t :=
          (ha.smul hp).intervalIntegrable 0 t
        rw [intervalIntegral.integral_add (hw1.add hk1) hp1,
          intervalIntegral.integral_add hw1 hk1,
          intervalIntegral.integral_smul, intervalIntegral.integral_smul_const]
  have hc : a (t:ℝ) + eta * ∫ u in 0..(t:ℝ), a u = 1 := by
    dsimp only [a]
    rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr heta.ne'), integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp
    ring
  have hd := damped_primitive_vector_identity eta t g hg
  change a t • P t + eta • (∫ u in 0..(t:ℝ), a u • P u) = _ at hd
  change a t • y t + eta • (∫ u in 0..(t:ℝ), a u • y u) = _
  rw [he, hrel t t.property, ← hd]
  change a t • (sigma • w t + k + P t) + eta •
    (sigma • (∫ u in 0..(t:ℝ), a u • w u) + (∫ u in 0..(t:ℝ), a u) • k +
      ∫ u in 0..(t:ℝ), a u • P u) = _
  have hc' : a t = 1 - eta * ∫ u in 0..(t:ℝ), a u := by linarith
  change _ = sigma • (a t • w t + eta • (∫ u in 0..(t:ℝ), a u • w u)) + k +
    (a t • P t + eta • (∫ u in 0..(t:ℝ), a u • P u))
  rw [hc']
  module

open SqrtDiffusion.Algorithm.Execution
/-- The literal clock derivative. No stochastic time-change theorem is assumed. -/
theorem hasDerivAt_correctorClock (eta : ℝ) (heta : 0 < eta) (u : ℝ) :
    HasDerivAt (correctorClock eta) (Real.exp (2*eta*u)) u := by
  have H := (((Real.hasDerivAt_exp (2*eta*u)).comp u
    ((hasDerivAt_id u).const_mul (2*eta))).sub_const 1).div_const (2*eta)
  convert H using 1
  · rfl
  · field_simp

/-- Ordinary monotone change of variables, valid without continuity of the forcing. -/
theorem correctorClock_integral_substitution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (eta : ℝ) (heta : 0 < eta) (tau : ℝ) (D : ℝ → E) :
    (∫ u in 0..tau, Real.exp (2*eta*u) • D (correctorClock eta u)) =
      ∫ v in 0..correctorClock eta tau, D v := by
  have H := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := D) (a := 0) (b := tau) (continuous_correctorClock eta).continuousOn
    (fun u _ => hasDerivAt_correctorClock eta heta u)
    (fun u _ => (Real.exp_pos (2*eta*u)).le)
  simpa only [Function.comp_apply, correctorClock_zero] using H
/-- The pulled forcing is genuinely locally integrable for any measurable bounded drift. -/
theorem locallyIntegrable_clockPulledDrift {ι : Type*} [Fintype ι]
    (eta R : ℝ) (hR : 0 ≤ R) (D : ℝ → EuclideanSpace ℝ ι)
    (hD : Measurable D) (hbound : ∀ u, ‖D u‖ ≤ R) :
    LocallyIntegrable (fun u => Real.exp (2*eta*u) • D (correctorClock eta u)) volume := by
  have hi : LocallyIntegrable (fun u => D (correctorClock eta u)) volume :=
    (continuous_const (y := R)).locallyIntegrable.mono
      (hD.comp (continuous_correctorClock eta).measurable).aestronglyMeasurable
      (ae_of_all _ (fun u => by simpa only [Real.norm_eq_abs, abs_of_nonneg hR] using hbound (correctorClock eta u)))
  exact hi.continuous_smul (by fun_prop)
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta
local notation "D" => baselineDrift hJ s h eta R z m stored score
local notation "W" => noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore
local notation "B" => physicalNoisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore

def clockPulledBaselineDrift (ω : Ω) (u : ℝ) : EuclideanSpace ℝ ι :=
  Real.exp (2*eta*u) • intervalZero D (correctorClock eta u) ω

include heta hh hR hz hm hp hscore in
theorem locallyIntegrable_clockPulledBaselineDrift (ω : Ω) :
    LocallyIntegrable (clockPulledBaselineDrift hJ s h eta R z m stored score ω) volume := by
  unfold clockPulledBaselineDrift
  apply locallyIntegrable_clockPulledDrift eta R hR (fun u => intervalZero D u ω)
  · have hY : IsProgressive (brownianHistoryFiltration horizon) Y :=
      fun t => (isProgressive_brownianValue horizon t).const_smul (Real.sqrt (2*eta))
    have hD := isProgressive_labelledDrift hJ s h eta R z m stored score
      horizon hz hm hp hscore Y hY
    exact (measurable_intervalZero D (measurable_process _ horizon D hD)).comp
      (measurable_id.prodMk measurable_const)
  · intro u
    by_cases hu : u ∈ Icc 0 (correctorClock eta h)
    · rw [intervalZero_of_mem D ⟨u,hu⟩]
      exact norm_labelledDrift_le hJ s h eta R z m stored score heta hR _ ω _
    · rw [intervalZero_of_not_mem D hu, norm_zero]
      exact hR

def physicalStateReal (ω : Ω) (u : ℝ) : EuclideanSpace ℝ ι :=
  correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u) +
    Real.exp (-eta*u) • Y (physicalClockNode heta hh u) ω

/-- Literal physical state obtained by undoing the pinned normalized clock change. -/
def physicalState (ω : Ω) (t : Icc 0 h) : EuclideanSpace ℝ ι :=
  correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + (t : ℝ)) +
    Real.exp (-eta*(t:ℝ)) • Y (physicalClockNode heta hh t) ω

include hR hz hm hp hscore in
theorem clockPulledBaselineDrift_relation (ω : Ω) (t : Icc 0 h) :
    Y (physicalClockNode heta hh t) ω =
      Real.sqrt (2*eta) • W ω (physicalClockNode heta hh t) +
      ∫ u in 0..(t:ℝ), clockPulledBaselineDrift hJ s h eta R z m stored score ω u := by
  have he := noisePath_equation hJ s h eta R z m stored score heta hh hR hz hm hp hscore
    ω (physicalClockNode heta hh t)
  have h0 : Y ⟨0,le_rfl,horizon⟩ ω = Real.sqrt (2*eta) • W ω ⟨0,le_rfl,horizon⟩ := by
    have hw0 := brownianCompensatedPath_initial horizon
      (brownianCoefficient hJ s h eta R z m stored score)
      (isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore)
      (div_nonneg hR (Real.sqrt_nonneg (2*eta)))
      (norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR) 1 ω
    change W ω ⟨0,le_rfl,horizon⟩ = ω.2 ⟨0,le_rfl,horizon⟩ at hw0
    simp only [correctorBrownianBaseline, brownianValue, hw0]
  have hi : (∫ u in Icc 0 (physicalClockNode heta hh t).val, intervalZero D u ω) =
      ∫ u in 0..(t:ℝ), clockPulledBaselineDrift hJ s h eta R z m stored score ω u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (physicalClockNode heta hh t).property.1]
    change (∫ u in 0..correctorClock eta (projIcc 0 h hh t), intervalZero D u ω) = _
    rw [projIcc_of_mem hh t.property]
    exact (correctorClock_integral_substitution eta heta t (fun u => intervalZero D u ω)).symm
  rw [h0, hi, smul_sub] at he
  apply (sub_left_inj).mp
  convert he using 1
  abel
omit [MeasurableSpace H] in
/-- The pulled forcing is exactly the physical clipped score discrepancy. -/
theorem weighted_clockPulledBaselineDrift (ω : Ω) (t : Icc 0 h) :
    Real.exp (-eta*(t:ℝ)) • clockPulledBaselineDrift hJ s h eta R z m stored score ω t =
      correctorClip R ((1+eta) •
        (Oracle.normalizedField score (s+(t:ℝ)) (physicalState hJ s h eta z m stored heta hh ω t) -
          correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + (t:ℝ)))) := by
  have ht : correctorClock eta t ∈ Icc 0 (correctorClock eta h) :=
    ⟨correctorClock_nonneg heta t.property.1,
      (correctorClock_strictMono heta).monotone t.property.2⟩
  have hn : (⟨correctorClock eta t, ht⟩ : Icc 0 (correctorClock eta h)) = physicalClockNode heta hh t := by
    apply Subtype.ext
    simp only [physicalClockNode, projIcc_of_mem hh t.property]
  rw [clockPulledBaselineDrift, intervalZero_of_mem D ⟨correctorClock eta t,ht⟩ ω]
  simp only [baselineDrift, labelledDrift, run_driftProgram, ht, ↓reduceIte,
    run_driftCore, driftQuery, driftReply, Oracle.ScoreEvaluation.evaluate_eq,
    correctorQueryTime, correctorInverseClock_clock heta, queryPoint]
  simp only [physicalState, hn, smul_smul]
  rw [← Real.exp_add, ← Real.exp_add]
  rw [show -eta*(t:ℝ) + (2*eta*t + -eta*t) = 0 by ring, Real.exp_zero, one_smul]

include hR hz hm hp hscore in
theorem physicalNoisePath_vector_formula (ω : Ω) (t : Icc 0 h) :
    B ω t = Real.exp (-eta*(t:ℝ)) • W ω (physicalClockNode heta hh t) +
      eta • ∫ u in 0..(t:ℝ), Real.exp (-eta*u) • W ω (physicalClockNode heta hh u) := by
  change dampedClockPathTransform heta hh (W ω) t = _
  rw [dampedClockPathTransform_vector_apply]
  simp only [dampedClockVector, projIcc_of_mem hh t.property]
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.property.1] at hu
  simp only [projIcc_of_mem hh (show u ∈ Icc 0 h from ⟨hu.1,hu.2.trans t.property.2⟩)]

/-- Literal pinned physical drift, including the guide forcing and clipped discrepancy. -/
def physicalDrift (ω : Ω) (u : ℝ) : EuclideanSpace ℝ ι :=
  (1+eta) • correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u) -
    eta • physicalStateReal hJ s h eta z m stored heta hh ω u +
    correctorClip R ((1+eta) •
      (Oracle.normalizedField score (s+u) (physicalStateReal hJ s h eta z m stored heta hh ω u) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)))

include hR hz hm hp hscore in
/-- Genuine integrability of the literal physical drift on every physical prefix. -/
theorem intervalIntegrable_physicalDrift (ω : Ω) (t : Icc 0 h) :
    IntervalIntegrable
      (physicalDrift hJ s h eta R z m stored score heta hh ω) volume 0 t := by
  let y : ℝ → EuclideanSpace ℝ ι := fun u => Y (physicalClockNode heta hh u) ω
  let g := clockPulledBaselineDrift hJ s h eta R z m stored score ω
  let a : ℝ → ℝ := fun u => Real.exp (-eta*u)
  let G : ℝ → EuclideanSpace ℝ ι := fun u =>
    correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)
  let M : ℝ → EuclideanSpace ℝ ι := fun u =>
    correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)
  have hn : Continuous (physicalClockNode heta hh) :=
    ((continuous_correctorClock eta).comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  have hy : Continuous y := (ω.2.continuous.comp hn).const_smul (Real.sqrt (2*eta))
  have hg := locallyIntegrable_clockPulledBaselineDrift hJ s h eta R z m stored score heta hh hR hz hm hp hscore ω
  have ha : Continuous a := by unfold a; fun_prop
  have hGc : Continuous G :=
    (continuous_correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1)).comp (by fun_prop)
  have hGi : IntervalIntegrable (fun u => (1+eta) • M u - eta • G u) volume 0 t :=
    (intervalIntegrable_iff').mpr
      ((((locallyIntegrable_correctorGuidingMean_comp hJ s h eta
            (z ω.1) (m ω.1) (stored ω.1)).smul (1+eta)).sub
        (hGc.locallyIntegrable.smul eta)).integrableOn_isCompact isCompact_uIcc)
  have hvi : IntervalIntegrable (fun u => eta • (a u • y u)) volume 0 t :=
    ((ha.smul hy).intervalIntegrable 0 t).smul eta
  have hfi : IntervalIntegrable (fun u => a u • g u) volume 0 t :=
    ((intervalIntegrable_iff').mpr (hg.integrableOn_isCompact isCompact_uIcc)).continuousOn_smul ha.continuousOn
  apply ((hGi.sub hvi).add hfi).congr_uIoo
  intro u hu
  rw [uIoo_of_le t.property.1] at hu
  have hu' : u ∈ Icc 0 h := ⟨hu.1.le,hu.2.le.trans t.property.2⟩
  have hf := weighted_clockPulledBaselineDrift hJ s h eta R z m stored score heta hh ω ⟨u,hu'⟩
  dsimp only [Pi.add_apply, Pi.sub_apply, a,g]
  rw [hf]
  dsimp only [physicalDrift, physicalStateReal, physicalState, G, M, y]
  module

include hR hz hm hp hscore in
theorem physicalState_integralEquation (ω : Ω) (t : Icc 0 h) :
    physicalState hJ s h eta z m stored heta hh ω t = z ω.1 +
      Real.sqrt (2*eta) • B ω t +
      ∫ u in 0..(t:ℝ), physicalDrift hJ s h eta R z m stored score heta hh ω u := by
  let y : ℝ → EuclideanSpace ℝ ι := fun u => Y (physicalClockNode heta hh u) ω
  let w : ℝ → EuclideanSpace ℝ ι := fun u => W ω (physicalClockNode heta hh u)
  let g := clockPulledBaselineDrift hJ s h eta R z m stored score ω
  let a : ℝ → ℝ := fun u => Real.exp (-eta*u)
  let G : ℝ → EuclideanSpace ℝ ι := fun u =>
    correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)
  let M : ℝ → EuclideanSpace ℝ ι := fun u =>
    correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)
  have hn : Continuous (physicalClockNode heta hh) :=
    ((continuous_correctorClock eta).comp
      (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  have hw : Continuous w := (W ω).continuous.comp hn
  have hy : Continuous y := (ω.2.continuous.comp hn).const_smul (Real.sqrt (2*eta))
  have hg := locallyIntegrable_clockPulledBaselineDrift hJ s h eta R z m stored score heta hh hR hz hm hp hscore ω
  have hv := damped_volterra_identity eta (Real.sqrt (2*eta)) h heta y w hw 0 g hg
    (fun u hu => by
      simpa only [add_zero] using clockPulledBaselineDrift_relation hJ s h eta R z m stored score
        heta hh hR hz hm hp hscore ω ⟨u,hu⟩) t
  have hb := physicalNoisePath_vector_formula hJ s h eta R z m stored score heta hh hR hz hm hp hscore ω t
  change B ω t = a t • w t + eta • (∫ u in 0..(t:ℝ), a u • w u) at hb
  change a t • y t + eta • (∫ u in 0..(t:ℝ), a u • y u) =
    Real.sqrt (2*eta) • (a t • w t + eta • (∫ u in 0..(t:ℝ), a u • w u)) + 0 +
      ∫ u in 0..(t:ℝ), a u • g u at hv
  rw [← hb, add_zero] at hv
  have hG := correctorGuide_integralEquation_of_nonneg hJ s eta hh heta
    (z ω.1) (m ω.1) (stored ω.1) t.property
  change G t = z ω.1 + ∫ u in 0..(t:ℝ), (1+eta) • M u - eta • G u at hG
  have ha : Continuous a := by unfold a; fun_prop
  have hGc : Continuous G :=
    (continuous_correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1)).comp (by fun_prop)
  have hGi : IntervalIntegrable (fun u => (1+eta) • M u - eta • G u) volume 0 t :=
    (intervalIntegrable_iff').mpr
      ((((locallyIntegrable_correctorGuidingMean_comp hJ s h eta
            (z ω.1) (m ω.1) (stored ω.1)).smul (1+eta)).sub
        (hGc.locallyIntegrable.smul eta)).integrableOn_isCompact isCompact_uIcc)
  have hvi : IntervalIntegrable (fun u => a u • y u) volume 0 t :=
    (ha.smul hy).intervalIntegrable 0 t
  have hevi : IntervalIntegrable (fun u => eta • (a u • y u)) volume 0 t := hvi.smul eta
  have hfi : IntervalIntegrable (fun u => a u • g u) volume 0 t :=
    ((intervalIntegrable_iff').mpr (hg.integrableOn_isCompact isCompact_uIcc)).continuousOn_smul ha.continuousOn
  have hi : (∫ u in 0..(t:ℝ), physicalDrift hJ s h eta R z m stored score heta hh ω u) =
      (∫ u in 0..(t:ℝ), (1+eta) • M u - eta • G u) -
      eta • (∫ u in 0..(t:ℝ), a u • y u) + (∫ u in 0..(t:ℝ), a u • g u) := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hGi hevi,
      ← intervalIntegral.integral_add (hGi.sub hevi) hfi]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    have hu' : u ∈ Icc 0 h := ⟨hu.1,hu.2.trans t.property.2⟩
    have hf := weighted_clockPulledBaselineDrift hJ s h eta R z m stored score heta hh ω ⟨u,hu'⟩
    dsimp only [a,g]
    rw [hf]
    dsimp only [physicalDrift, physicalStateReal, physicalState, G, M, y]
    module
  rw [hi]
  change G t + a t • y t = _
  rw [hG]
  have hv' := eq_sub_iff_add_eq.mpr hv
  rw [hv']
  abel
include hR hz hm hp hscore in
/-- The actual tilted law supplies the original initial state without a raw-path restriction. -/
theorem physicalState_initial_ae (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
      physicalState hJ s h eta z m stored heta hh ω ⟨0,le_rfl,hh⟩ = z ω.1 := by
  filter_upwards [brownianBaseline_initial_ae hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ] with ω hω
  have hn : physicalClockNode heta hh 0 = ⟨0,le_rfl,horizon⟩ := by
    apply Subtype.ext
    simp [physicalClockNode]
  simp only [physicalState, hn, hω, smul_zero, add_zero]
  simpa using correctorGuide_self_of_nonneg hJ s eta hh (z ω.1) (m ω.1) (stored ω.1)

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
