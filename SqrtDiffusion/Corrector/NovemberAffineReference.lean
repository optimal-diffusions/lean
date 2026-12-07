import SqrtDiffusion.Diffusion.ReverseChannelMarginals
import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Diffusion.WeakAdditiveSolution
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The Gaussian reference is built from the actual reverse solution with
point-mass data prior: its noise has ordinary Ornstein--Uhlenbeck dynamics.
No Gaussian law for that noise is assumed. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "δ" => Measure.dirac (0 : E)
local notation "γ" => stdGaussian E

theorem outputLaw_dirac_zero (s : ℝ) : Channel.outputLaw δ s = γ := by
  unfold Channel.outputLaw Channel.scaledOutput
  rw [Measure.dirac_prod,Measure.map_map (by fun_prop) measurable_prodMk_left]
  simp [Function.comp_def]

theorem posteriorMean_dirac_zero (s : ℝ) (z : E) :
    Channel.posteriorMean δ s z = 0 := by
  rw [Channel.posteriorMean_eq_integral, Channel.posterior_integral_eq_normalized]
  simp

theorem reverseDrift_dirac_zero (η s : ℝ) (z : E) :
    reverseDrift δ η s z = -(η • z) := by
  simp [reverseDrift, posteriorMean_dirac_zero]

variable {h η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η)

/-- The actual OU solution against a specified continuous Brownian input. -/
def ouInput (z : E) (w : VectorPath 0 h ι) : VectorPath 0 h ι :=
  reverseSolutionPath δ (D := 0) (by norm_num)
    (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0)
    hη hh (z,w)

theorem measurable_ouInput : Measurable (fun p : E × VectorPath 0 h ι => ouInput hh hη p.1 p.2) :=
  measurable_reverseSolutionPath δ (D := 0) (by norm_num)
    (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh

theorem measurable_ouInput_eval (t : Icc 0 h) :
    Measurable (fun p : E × VectorPath 0 h ι => ouInput hh hη p.1 p.2 t) :=
  measurable_reverseSolutionPath_eval δ (D := 0) (by norm_num)
    (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh t

theorem measurable_ouInput_zero_eval (t : Icc 0 h) :
    Measurable (fun w : VectorPath 0 h ι => ouInput hh hη 0 w t) := by
  have hp : Measurable (fun w : VectorPath 0 h ι => ((0:E),w)) :=
    measurable_const.prodMk measurable_id
  change Measurable ((fun p : E × VectorPath 0 h ι => ouInput hh hη p.1 p.2 t) ∘
    (fun w : VectorPath 0 h ι => ((0:E),w)))
  exact (measurable_ouInput_eval hh hη t).comp hp

theorem ouInput_equation (z : E) (w : VectorPath 0 h ι) (t : Icc 0 h) :
    ouInput hh hη z w t = z + Real.sqrt (2*η) • (w t-w ⟨0,le_rfl,hh⟩) +
      ∫ u in 0..t.val, -(η • forcingExtension hh (ouInput hh hη z w) u) := by
  simpa only [ouInput,reverseDrift_dirac_zero] using
    reverseSolutionPath_equation δ (D := 0) (by norm_num)
      (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh (z,w) t

theorem ouInput_stationary (t : Icc 0 h) :
    ( (γ).prod (vectorPathLaw hh ι)).map (fun p => ouInput hh hη p.1 p.2 t) = γ := by
  simpa only [ouInput,outputLaw_dirac_zero] using
    reverseSolutionPath_eval_law δ (D := 0) (by norm_num)
      (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh t

/-- The deterministic homogeneous OU flow from a fixed start. -/
def ouLine (η : ℝ) (z : E) : VectorPath 0 h ι :=
  ⟨fun t => Real.exp (-η*t.val) • z,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const⟩

theorem ouLine_integral (z : E) (t : Icc 0 h) :
    (∫ u in 0..t.val, -(η • forcingExtension hh (ouLine η z) u)) = ouLine η z t-z := by
  let L := fun t : ℝ => Real.exp (-η*t) • z
  have hCont : Continuous (fun t => -(η • L t)) := by unfold L; fun_prop
  have hDerivative (u : ℝ) : HasDerivAt L (-(η • L u)) u := by
    have h := (((hasDerivAt_id u).const_mul (-η)).exp).smul_const z
    change HasDerivAt L (-(η • (Real.exp (-η*u) • z))) u
    rw [← neg_smul,smul_smul,mul_comm]
    simpa only [L,id_eq,mul_one] using h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hDerivative u) (hCont.intervalIntegrable 0 t.val)
  have hEq : (∫ u in 0..t.val, -(η • forcingExtension hh (ouLine η z) u)) =
      ∫ u in 0..t.val, -(η • L u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.2.1] at hu
    change -(η • forcingExtension hh (ouLine η z) u) = -(η • L u)
    rw [forcingExtension_of_mem hh _ ⟨hu.1,hu.2.trans t.2.2⟩]
    rfl
  rw [hEq,he]
  simp [ouLine,L]

set_option maxHeartbeats 1500000 in
/-- Exact linear decomposition of a single actual OU path, before taking
any law or using Gaussianity. -/
theorem ouInput_add_initial (z : E) (w : VectorPath 0 h ι) :
    ouInput hh hη z w = ouLine η z + ouInput hh hη 0 w := by
  let N := ouInput hh hη 0 w
  let L := ouLine (h := h) η z
  apply reverseSolutionPath_eq_of_isSolution δ (D := 0) (by norm_num)
    (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh (z,w)
  intro t
  have hn := reverseSolutionPath_isSolution δ (D := 0) (by norm_num)
    (by simp : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh (0,w) t
  change N t = 0 + forcingIncrement hh (Real.sqrt (2*η) • w) t +
    (∫ u in 0..t.val, reverseDrift δ η u (forcingExtension hh N u)) at hn
  change L t+N t = z + forcingIncrement hh (Real.sqrt (2*η) • w) t +
    (∫ u in 0..t.val, reverseDrift δ η u (forcingExtension hh (L+N) u))
  simp_rw [reverseDrift_dirac_zero] at hn ⊢
  have hiL : IntervalIntegrable (fun u => -(η • forcingExtension hh L u)) volume 0 t.val :=
    ((forcingExtension hh L).continuous.const_smul η).neg.intervalIntegrable _ _
  have hiN : IntervalIntegrable (fun u => -(η • forcingExtension hh N u)) volume 0 t.val :=
    ((forcingExtension hh N).continuous.const_smul η).neg.intervalIntegrable _ _
  have hadd : (fun u => -(η • forcingExtension hh (L+N) u)) =
      (fun u => -(η • forcingExtension hh L u)+ -(η • forcingExtension hh N u)) := by
    funext u
    change -(η • (forcingExtension hh L u+forcingExtension hh N u)) = _
    rw [smul_add,neg_add_rev,add_comm]
  rw [hadd,intervalIntegral.integral_add hiL hiN,ouLine_integral hh z t]
  rw [show ouLine η z t = L t from rfl,hn]
  abel

def scaledGaussian (c : ℝ) : Measure E :=
  (γ).map (fun x : E => c • x)

instance scaledGaussian_isProbability (c : ℝ) :
    IsProbabilityMeasure (scaledGaussian (ι := ι) c) := by
  unfold scaledGaussian
  infer_instance

theorem charFun_scaled_stdGaussian (c : ℝ) (v : E) :
    charFun (scaledGaussian c) v =
      Complex.exp ((-(c^2)*‖v‖^2/2 : ℝ) : ℂ) := by
  rw [scaledGaussian,charFun_map_smul,charFun_stdGaussian,norm_smul,Real.norm_eq_abs]
  have he : (↑(|c| * ‖v‖) : ℂ)^2 = ((c^2*‖v‖^2 : ℝ) : ℂ) := by
    exact_mod_cast (show (|c| * ‖v‖)^2 = c^2*‖v‖^2 by rw [mul_pow,sq_abs])
  rw [he]
  push_cast
  ring_nf

/-- Remove a specified independent Gaussian summand from a standard
Gaussian law. The unknown summand need not initially be Gaussian. -/
theorem law_of_remaining_gaussian (a c : ℝ) (ν : Measure E) [IsProbabilityMeasure ν]
    (hs : a^2+c^2 = 1)
    (hLaw : ((scaledGaussian a).prod ν).map (fun p : E × E => p.1+p.2) = γ) :
    ν = scaledGaussian c := by
  apply Measure.ext_of_charFun
  funext v
  have hl := congrArg (fun μ : Measure E => charFun μ v) hLaw
  have hl' : charFun (scaledGaussian a) v * charFun ν v = charFun γ v := by
    simpa only [charFun_map_add_prod_eq_mul,Pi.mul_apply] using hl
  have hne : charFun (scaledGaussian a) v ≠ 0 := by
    rw [charFun_scaled_stdGaussian]
    exact Complex.exp_ne_zero _
  apply mul_left_cancel₀ hne
  rw [hl',charFun_scaled_stdGaussian,charFun_scaled_stdGaussian,← Complex.exp_add,charFun_stdGaussian]
  congr 1
  push_cast
  have hp : (a : ℂ)^2+(c : ℂ)^2 = 1 := by exact_mod_cast hs
  calc
    -(↑‖v‖ : ℂ)^2/2 = -(1 : ℂ)* (↑‖v‖ : ℂ)^2/2 := by ring
    _ = _ := by rw [← hp]; ring

set_option maxHeartbeats 450000 in
/-- The zero-start OU noise at deterministic time has exactly the variance
left after removing the independent decayed stationary start. -/
theorem ouInput_zero_marginal (t : Icc 0 h) :
    (vectorPathLaw hh ι).map (fun w => ouInput hh hη 0 w t) =
      (γ).map (fun g : E => Real.sqrt (1-Real.exp (-2*η*t.val)) • g) := by
  let a := Real.exp (-η*t.val)
  let c := Real.sqrt (1-Real.exp (-2*η*t.val))
  let f := fun z : E => a • z
  let n := fun w : VectorPath 0 h ι => ouInput hh hη 0 w t
  let ν := (vectorPathLaw hh ι).map n
  have hf : Measurable f := by unfold f; fun_prop
  have hn : Measurable n := measurable_ouInput_zero_eval hh hη t
  have hmap : ((scaledGaussian a).prod ν).map (fun p : E × E => p.1+p.2) = γ := by
    change (((γ).map f).prod ((vectorPathLaw hh ι).map n)).map
      (fun p : E × E => p.1+p.2) = γ
    have hadd : Measurable (fun p : E × E => p.1+p.2) := measurable_fst.add measurable_snd
    rw [Measure.map_prod_map _ _ hf hn, Measure.map_map hadd (hf.prodMap hn)]
    have he : (fun p : E × E => p.1+p.2) ∘ Prod.map f n =
        fun p : E × VectorPath 0 h ι => ouInput hh hη p.1 p.2 t := by
      funext p
      rw [ouInput_add_initial hh hη p.1 p.2]
      rfl
    rw [he]
    exact ouInput_stationary hh hη t
  have hs : a^2+c^2 = 1 := by
    have hηt : -2*η*t.val ≤ 0 := by nlinarith [mul_nonneg hη t.2.1]
    have hc : c^2 = 1-Real.exp (-2*η*t.val) :=
      Real.sq_sqrt (sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hηt))
    have ha : a^2 = Real.exp (-2*η*t.val) := by
      unfold a
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    linarith
  let : IsProbabilityMeasure ν := by unfold ν; infer_instance
  change ν = scaledGaussian c
  exact law_of_remaining_gaussian a c ν hs hmap

/-- Brownian input on the actual labelled reference carrier, with
independent increments in the raw history filtration. -/
theorem referenceBrownian
    {L : Type*} [MeasurableSpace L] (μ : Measure L) [IsProbabilityMeasure μ] :
    IsFilteredBrownianPath hh (brownianHistoryFiltration hh) (μ.prod (vectorPathLaw hh ι)) Prod.snd := by
  refine ⟨inferInstance,measurable_snd,stronglyAdapted_brownianValue hh,?_,?_⟩
  · exact Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) hh)
  · intro t A hA
    ext C hC
    change (((μ.prod (vectorPathLaw hh ι)).restrict A).map
      (futureObservation (H := L) (ι := ι) t)) C = _
    rw [Measure.map_apply (measurable_futureObservation t) hC,
      Measure.restrict_apply ((measurable_futureObservation t) hC),
      Measure.smul_apply,smul_eq_mul,inter_comm]
    exact brownianHistory_freshness hh μ t hA hC

/-- Reference with any deterministic mean satisfying the affine ordinary
integral equation. The noise is the actual zero-start homogeneous OU path. -/
def affineReference (mean : VectorPath 0 h ι) (w : Unit × VectorPath 0 h ι) :
    VectorPath 0 h ι := mean+ouInput hh hη 0 w.2

set_option maxHeartbeats 1500000 in
theorem affineReference_weak
    (z : E) (mean : VectorPath 0 h ι) (μ : ℝ → E)
    (hi : IntervalIntegrable (fun u => μ u-η • forcingExtension hh mean u) volume 0 h)
    (hMean : ∀ t : Icc 0 h,
      mean t = z + ∫ u in 0..t.val, μ u-η • forcingExtension hh mean u) :
    IsWeakAdditiveSolution hh η z (fun u y => μ u-η • y)
      (brownianHistoryFiltration hh) ((Measure.dirac ()).prod (vectorPathLaw hh ι))
      Prod.snd (affineReference hh hη mean) := by
  let S := (Measure.dirac ()).prod (vectorPathLaw hh ι)
  have hb : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) S Prod.snd :=
    referenceBrownian hh (Measure.dirac ())
  let N := fun w : Unit × VectorPath 0 h ι => ouInput hh hη 0 w.2
  let d := fun u => μ u-η • forcingExtension hh mean u
  let e := fun w (u : ℝ) => -(η • forcingExtension hh (N w) u)
  have hmeas : Measurable N :=
    (measurable_ouInput hh hη).comp (measurable_const.prodMk measurable_snd)
  have had : StronglyAdapted (brownianHistoryFiltration hh) (fun t w => N w t) :=
    stronglyAdapted_reverseHistoryValue δ (D := 0) (by norm_num)
      (by simp : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂δ) ≤ ENNReal.ofReal 0) hη hh
      (fun _ : Unit => (0:E)) measurable_const
  have he (w : Unit × VectorPath 0 h ι) : IntervalIntegrable (e w) volume 0 h :=
    ((forcingExtension hh (N w)).continuous.const_smul η).neg.intervalIntegrable _ _
  have hsplit (w : Unit × VectorPath 0 h ι) :
      (fun u => μ u-η • forcingExtension hh (affineReference hh hη mean w) u) =
        fun u => d u+e w u := by
    funext u
    change μ u - η • (forcingExtension hh mean u+forcingExtension hh (N w) u) = _
    rw [smul_add]
    dsimp [d,e]
    abel
  refine ⟨hb,measurable_const.add hmeas, fun t => stronglyMeasurable_const.add (had t),?_,?_⟩
  · exact Filter.Eventually.of_forall fun w => by rw [hsplit]; exact hi.add (he w)
  · filter_upwards [hb.initial] with w hw
    intro t
    rw [hsplit, intervalIntegral.integral_add
      (hi.mono_set (by simpa [uIcc_of_le t.2.1,uIcc_of_le hh] using Icc_subset_Icc_right t.2.2))
      ((he w).mono_set (by simpa [uIcc_of_le t.2.1,uIcc_of_le hh] using Icc_subset_Icc_right t.2.2))]
    change mean t+N w t = _
    have hn := ouInput_equation hh hη (0:E) w.2 t
    change N w t = 0+Real.sqrt (2*η) • (w.2 t-w.2 ⟨0,le_rfl,hh⟩) +
      (∫ u in 0..t.val, e w u) at hn
    change w.2 ⟨0,le_rfl,hh⟩ = 0 at hw
    rw [hw,sub_zero,zero_add] at hn
    rw [hMean t, hn]
    abel

set_option maxHeartbeats 450000 in
theorem affineReference_marginal (mean : VectorPath 0 h ι) (t : Icc 0 h) :
    ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map (fun w => affineReference hh hη mean w t) =
      (γ).map (fun n : E => mean t+Real.sqrt (1-Real.exp (-2*η*t.val)) • n) := by
  let f := fun n : E => mean t+n
  let o := fun w : VectorPath 0 h ι => ouInput hh hη 0 w t
  have hf : Measurable f := measurable_const.add measurable_id
  have ho : Measurable o := measurable_ouInput_zero_eval hh hη t
  change ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map ((f ∘ o) ∘ Prod.snd) = _
  rw [← Measure.map_map (hf.comp ho) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    ← Measure.map_map hf ho, ouInput_zero_marginal hh hη t,
    Measure.map_map hf (by fun_prop)]
  rfl

end SqrtDiffusion.Corrector.November
