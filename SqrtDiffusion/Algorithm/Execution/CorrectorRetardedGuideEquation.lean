import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedGuide
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Literal v3 retarded guide: integrability and closed integral equation

The selected finite-array forcing is locally integrable, including at stored joins.
The guide preserves the raw initial value and satisfies its forced linear integral
equation. No ODE, integrability, or continuity of the selected derivative is assumed.
The nonconstant clock hypothesis eta != 1 includes the manuscript range eta <= 1/2.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

private theorem locallyIntegrable_ite {f g : ℝ → E} {p : ℝ → Prop}
    [DecidablePred p] (hp : MeasurableSet {t | p t})
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun t => if p t then f t else g t) volume := by
  have H := (hf.indicator hp).add (hg.indicator hp.compl)
  convert H using 1
  ext t
  by_cases ht : p t <;> simp [ht]

/-- Literal panel selection stays locally integrable after any continuous time change.
This includes constant clocks and requires no nondegeneracy of the panel lengths. -/
theorem locallyIntegrable_correctorStoredDerivative_comp (m : E)
    (stored : CorrectorStored J ι) {q : ℝ → ℝ} (hq : Continuous q) :
    LocallyIntegrable (fun t => correctorStoredDerivative hJ s h m stored (q t)) volume := by
  have he : Continuous (fun t => Real.exp (q t - s) • m) :=
    (Real.continuous_exp.comp (hq.sub continuous_const)).smul continuous_const
  have hp (a b : ℝ) (v : Fin J → E) :
      Continuous (fun t => lobattoInterpolate hJ a b v (q t)) :=
    (continuous_lobattoInterpolate hJ a b v).comp hq
  rcases stored with stored | stored
  · cases stored with
    | none => simpa [correctorStoredDerivative, fineStoredDerivative] using he.locallyIntegrable
    | some v =>
      exact (he.add (hp s (s + h) v)).locallyIntegrable
  · cases stored with
    | none => simpa [correctorStoredDerivative, coarseStoredDerivative] using he.locallyIntegrable
    | some values =>
      apply he.locallyIntegrable.add
      change LocallyIntegrable (fun t => coarseSelectedCorrection hJ s h values (q t)) volume
      unfold coarseSelectedCorrection
      apply locallyIntegrable_ite
      · exact measurableSet_eq_fun hq.measurable measurable_const
      · exact (hp _ _ _).locallyIntegrable
      · change LocallyIntegrable (fun t => ∑ i : Fin J,
          if correctorPanelActive J s h i (q t) then
            lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
              (directCoarseEndpoint J s h i.succ) (values i) (q t) else 0) volume
        apply locallyIntegrable_finsetSum
        intro i _
        apply locallyIntegrable_ite
        · exact (measurableSet_le measurable_const hq.measurable).inter
            (measurableSet_lt hq.measurable measurable_const)
        · exact (hp _ _ _).locallyIntegrable
        · exact locallyIntegrable_zero

/-- Actual v3 forcing is locally integrable for every real strength and stored array. -/
theorem locallyIntegrable_retardedMean (eta : ℝ) (m : E)
    (stored : CorrectorStored J ι) :
    LocallyIntegrable (retardedMean hJ s h eta m stored) volume := by
  apply LocallyIntegrable.continuous_smul
  · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  · exact locallyIntegrable_correctorStoredDerivative_comp hJ s h m stored
      (continuous_const.add (continuous_const.mul continuous_id))

/-- The actual convolution integrand is integrable on every compact time interval. -/
theorem intervalIntegrable_retardedForcing (eta : ℝ) (m : E)
    (stored : CorrectorStored J ι) (tau a b : ℝ) :
    IntervalIntegrable (fun v => Real.exp (-eta * (tau - v)) •
      retardedMean hJ s h eta m stored v) volume a b := by
  apply (intervalIntegrable_iff').mpr
  apply LocallyIntegrable.integrableOn_isCompact _ isCompact_uIcc
  exact (locallyIntegrable_retardedMean hJ s h eta m stored).continuous_smul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))

/-- Integrating-factor identity for the literal convolution, including negative times. -/
theorem retardedGuide_integratingFactor (eta : ℝ) (z m : E)
    (stored : CorrectorStored J ι) (tau : ℝ) :
    retardedGuide hJ s h eta z m stored tau =
      Real.exp (-eta * tau) • (z + (1 + eta) •
        ∫ v in (0 : ℝ)..tau, Real.exp (eta * v) • retardedMean hJ s h eta m stored v) := by
  have he (v : ℝ) : Real.exp (-eta * (tau - v)) =
      Real.exp (-eta * tau) * Real.exp (eta * v) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [retardedGuide, he, mul_smul, intervalIntegral.integral_smul,
    smul_add, smul_comm (1 + eta) (Real.exp (-eta * tau))]

/-- Literal v3 guide continuity follows from the proved forcing integrability;
no continuity across selected-derivative joins is assumed. -/
theorem continuous_retardedGuide (eta : ℝ) (z m : E)
    (stored : CorrectorStored J ι) :
    Continuous (retardedGuide hJ s h eta z m stored) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun v => Real.exp (eta * v) •
      retardedMean hJ s h eta m stored v) volume a b := by
    apply (intervalIntegrable_iff').mpr
    apply LocallyIntegrable.integrableOn_isCompact _ isCompact_uIcc
    exact (locallyIntegrable_retardedMean hJ s h eta m stored).continuous_smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hc := intervalIntegral.continuous_primitive hi 0
  have hf : retardedGuide hJ s h eta z m stored = fun tau =>
      Real.exp (-eta * tau) • (z + (1 + eta) •
        ∫ v in (0 : ℝ)..tau, Real.exp (eta * v) • retardedMean hJ s h eta m stored v) :=
    funext (retardedGuide_integratingFactor hJ s h eta z m stored)
  rw [hf]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (continuous_const.add (hc.const_smul (1 + eta)))

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set Predictor Filter
open scoped Topology
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

omit [Fintype ι] in
private theorem continuousAt_panelIndicator {a b t : ℝ} {f : ℝ → E}
    (hf : ContinuousAt f t) (ha : t ≠ a) (hb : t ≠ b) :
    ContinuousAt (fun u => if a ≤ u ∧ u < b then f u else 0) t := by
  by_cases hl : a ≤ t
  · have hlt : a < t := lt_of_le_of_ne hl ha.symm
    by_cases hr : t < b
    · apply hf.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hlt hr] with u hu
      simp [hu.1.le, hu.2]
    · have hrt : b < t := lt_of_le_of_ne (le_of_not_gt hr) hb.symm
      apply (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hrt] with u hu
      change b < u at hu
      simp [not_lt.mpr hu.le]
  · apply (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (lt_of_not_ge hl)] with u hu
    change u < a at hu
    simp [not_le.mpr hu]

/-- The selected derivative is genuinely continuous away from the finite stored joins. -/
theorem continuousAt_correctorStoredDerivative_off_joins (m : E)
    (stored : CorrectorStored J ι) {t : ℝ} (ht : t ∉ correctorJoins J s h) :
    ContinuousAt (correctorStoredDerivative hJ s h m stored) t := by
  have he : Continuous (fun u => Real.exp (u - s) • m) :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul continuous_const
  rcases stored with stored | stored
  · cases stored with
    | none =>
      change ContinuousAt (fun u => Real.exp (u - s) • m + 0) t
      simpa only [add_zero] using he.continuousAt
    | some v => exact (he.add (continuous_lobattoInterpolate hJ s (s + h) v)).continuousAt
  · cases stored with
    | none =>
      change ContinuousAt (fun u => Real.exp (u - s) • m + 0) t
      simpa only [add_zero] using he.continuousAt
    | some v =>
      apply he.continuousAt.add
      have hn : t ≠ s + h := by
        intro H
        apply ht
        exact ⟨Fin.last J, by simpa using H.symm⟩
      have hp : ContinuousAt (correctorPanelSum hJ s (h := h) v) t := by
        unfold correctorPanelSum
        apply tendsto_finsetSum
        intro i _
        apply continuousAt_panelIndicator
        · exact (continuous_lobattoInterpolate hJ _ _ _).continuousAt
        · exact fun H => ht ⟨i.castSucc, H.symm⟩
        · exact fun H => ht ⟨i.succ, H.symm⟩
      apply hp.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hn] with u hu
      exact ite_eq_right hu

/-- A nonconstant retarded clock hits only finitely many selected-derivative joins. -/
theorem ae_continuousAt_retardedMean (eta : ℝ) (heta : eta ≠ 1) (m : E)
    (stored : CorrectorStored J ι) :
    ∀ᵐ t : ℝ, ContinuousAt (retardedMean hJ s h eta m stored) t := by
  let q : ℝ → ℝ := fun t => s + (1 - eta) * t
  have hq : Continuous q := continuous_const.add (continuous_const.mul continuous_id)
  have hi : Function.Injective q := by
    intro x y he
    dsimp [q] at he
    have hz : 1 - eta ≠ 0 := sub_ne_zero.mpr (Ne.symm heta)
    exact mul_left_cancel₀ hz (add_left_cancel he)
  have hf : (q ⁻¹' correctorJoins J s h).Finite :=
    Set.Finite.preimage hi.injOn (correctorJoins_finite J s h)
  have hae : ∀ᵐ t : ℝ, t ∉ q ⁻¹' correctorJoins J s h :=
    ae_iff.mpr (by
      simp only [not_not]
      change volume (q ⁻¹' correctorJoins J s h) = 0
      exact hf.measure_zero volume)
  filter_upwards [hae] with t ht
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
    ((continuousAt_correctorStoredDerivative_off_joins hJ s h m stored ht).comp hq.continuousAt)

/-- The literal v3 guide solves its forced linear ODE almost everywhere.
Only the nonconstant-clock restriction is needed; source strengths satisfy it. -/
theorem ae_hasDerivAt_retardedGuide (eta : ℝ) (heta : eta ≠ 1) (z m : E)
    (stored : CorrectorStored J ι) :
    ∀ᵐ t : ℝ, HasDerivAt (retardedGuide hJ s h eta z m stored)
      ((1 + eta) • retardedMean hJ s h eta m stored t -
        eta • retardedGuide hJ s h eta z m stored t) t := by
  let F : ℝ → E := fun v => Real.exp (eta * v) • retardedMean hJ s h eta m stored v
  have hF : Measurable F :=
    (measurable_id.const_mul eta).exp.smul
      (measurable_retardedMean hJ s h eta measurable_const measurable_const measurable_id)
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := by
    apply (intervalIntegrable_iff').mpr
    exact ((locallyIntegrable_retardedMean hJ s h eta m stored).continuous_smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_isCompact
        isCompact_uIcc
  filter_upwards [ae_continuousAt_retardedMean hJ s h eta heta m stored] with t ht
  have hc : ContinuousAt F t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul ht
  have hd := intervalIntegral.integral_hasDerivAt_right (hi 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have he := ((hasDerivAt_id t).const_mul (-eta)).exp
  have H := he.smul ((hd.const_smul (1 + eta)).const_add z)
  have hcancel : Real.exp (-eta * t) • F t = retardedMean hJ s h eta m stored t := by
    dsimp [F]
    rw [smul_smul, ← Real.exp_add]
    simp
  have hf : retardedGuide hJ s h eta z m stored = fun tau =>
      Real.exp (-eta * tau) • (z + (1 + eta) • ∫ v in (0 : ℝ)..tau, F v) :=
    funext (retardedGuide_integratingFactor hJ s h eta z m stored)
  rw [hf]
  convert H using 1
  · rfl
  · dsimp only [id_eq, Pi.smul_apply]
    rw [← hcancel]
    module

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set Predictor Filter
open scoped Topology
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

/-- Every coordinate of the actual guide is absolutely continuous, including across joins. -/
theorem absolutelyContinuousOnInterval_retardedGuide_apply (eta : ℝ) (z m : E)
    (stored : CorrectorStored J ι) (i : ι) (tau : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => retardedGuide hJ s h eta z m stored t i) 0 tau := by
  let F : ℝ → E := fun v => Real.exp (eta * v) • retardedMean hJ s h eta m stored v
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := by
    apply (intervalIntegrable_iff').mpr
    exact ((locallyIntegrable_retardedMean hJ s h eta m stored).continuous_smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_isCompact
        isCompact_uIcc
  have hip (a b : ℝ) : IntervalIntegrable (fun v => F v i) volume a b :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hi a b).1,
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hi a b).2⟩
  have hP := (hip 0 tau).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) left_mem_uIcc
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-eta * t)) := by fun_prop
  have hz : AbsolutelyContinuousOnInterval (fun _ : ℝ => z i) 0 tau :=
    (contDiff_const (c := z i)).contDiffOn.absolutelyContinuousOnInterval
  have H := he.contDiffOn.absolutelyContinuousOnInterval.mul (hz.add (hP.const_smul (1 + eta)))
  have hp (t : ℝ) : (∫ v in (0 : ℝ)..t, F v) i = ∫ v in (0 : ℝ)..t, F v i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm (hi 0 t)).symm
  convert H using 1
  ext t
  rw [retardedGuide_integratingFactor]
  change Real.exp (-eta * t) * (z i + (1 + eta) * (∫ v in (0 : ℝ)..t, F v) i) = _
  rw [hp]
  rfl

/-- Closed integral equation of the literal v3 guide, with the original raw initial value. -/
theorem retardedGuide_integralEquation (eta : ℝ) (heta : eta ≠ 1) (z m : E)
    (stored : CorrectorStored J ι) (tau : ℝ) :
    retardedGuide hJ s h eta z m stored tau = z +
      ∫ t in (0 : ℝ)..tau, (1 + eta) • retardedMean hJ s h eta m stored t -
        eta • retardedGuide hJ s h eta z m stored t := by
  let D : ℝ → E := fun t => (1 + eta) • retardedMean hJ s h eta m stored t -
    eta • retardedGuide hJ s h eta z m stored t
  have hi : IntervalIntegrable D volume 0 tau := by
    apply (intervalIntegrable_iff').mpr
    exact (((locallyIntegrable_retardedMean hJ s h eta m stored).smul (1 + eta)).sub
      ((continuous_retardedGuide hJ s h eta z m stored).locallyIntegrable.smul eta)).integrableOn_isCompact
        isCompact_uIcc
  ext i
  have H := (absolutelyContinuousOnInterval_retardedGuide_apply hJ s h eta z m stored i tau).integral_deriv_eq_sub
  have hd : ∀ᵐ t : ℝ, deriv (fun t => retardedGuide hJ s h eta z m stored t i) t = D t i := by
    filter_upwards [ae_hasDerivAt_retardedGuide hJ s h eta heta z m stored] with t ht
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [intervalIntegral.integral_congr_ae (hd.mono (fun _ H _ => H))] at H
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hi
  change (∫ t in (0 : ℝ)..tau, D t i) = (∫ t in (0 : ℝ)..tau, D t) i at hp
  rw [hp] at H
  simp only [retardedGuide_zero] at H
  change retardedGuide hJ s h eta z m stored tau i = z i + (∫ t in (0 : ℝ)..tau, D t) i
  linarith

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
