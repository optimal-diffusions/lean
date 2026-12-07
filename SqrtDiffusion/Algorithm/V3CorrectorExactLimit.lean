import SqrtDiffusion.Algorithm.V3CorrectorExactLaws
import SqrtDiffusion.Algorithm.V3CorrectorClaimAMain

/-!
# The total variation limit of the exact clipped corrector diffusions (`hlim`)

The exact reverse diffusion in the clock coordinates `σ` of the corrector tilt: the law `P₀` on
`H × VectorPath 0 (clock h)` that is the image of the exact physical law (`exactPhysicalLaw`) under the inverse
of the physical coordinate map `ω ↦ (label, Z(ω))` (`physicalToBaseline`, with
`physicalToBaseline ∘ physicalCoordinates = id`).  Since `physicalCoordinates` does not depend on the clipping
radius, `TV(Q*_{R+n}, P₀) ≤ TV(clippedPhysicalLaw, exactPhysicalLaw) ≤ (μ ⊗ Wiener){R + n < exitFunction}`
(`totalVariation_clipped_exact_le`), which tends to `0` because the exit function is finite.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open scoped Topology
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

/-- The physical time of a clock time `σ ∈ [0, clock h]`. -/
def clockInverseNode (σ : Icc 0 (correctorClock eta h)) : Icc 0 h :=
  projIcc 0 h hh (correctorInverseClock eta σ.1)

include heta in
theorem continuous_clockInverseNode : Continuous (clockInverseNode h eta hh) := by
  have hc : Continuous (fun σ : Icc 0 (correctorClock eta h) => correctorInverseClock eta σ.1) := by
    unfold correctorInverseClock
    refine Continuous.div_const (Continuous.log (by fun_prop) ?_) _
    intro σ
    nlinarith [σ.2.1, mul_nonneg heta.le σ.2.1]
  exact continuous_projIcc.comp hc

include heta in
theorem clockInverseNode_val (σ : Icc 0 (correctorClock eta h)) :
    ((clockInverseNode h eta hh σ : Icc 0 h) : ℝ) = correctorInverseClock eta σ.1 := by
  have := (correctorInverseClock_mem_iff (h := h) heta σ.2.1).mp σ.2
  exact projIcc_of_mem hh this |> congrArg Subtype.val

include heta in
theorem physicalClockNode_clockInverseNode (σ : Icc 0 (correctorClock eta h)) :
    Brownian.physicalClockNode heta hh ((clockInverseNode h eta hh σ : Icc 0 h) : ℝ) = σ := by
  apply Subtype.ext
  have h1 := clockInverseNode_val h eta heta hh σ
  have h2 : (projIcc 0 h hh ((clockInverseNode h eta hh σ : Icc 0 h) : ℝ) : ℝ) =
      ((clockInverseNode h eta hh σ : Icc 0 h) : ℝ) := projIcc_of_mem hh (clockInverseNode h eta hh σ).2 |> congrArg Subtype.val
  have h3 : ((projIcc 0 h hh ((clockInverseNode h eta hh σ : Icc 0 h) : ℝ) : Icc 0 h) : ℝ) =
      correctorInverseClock eta σ.1 := by rw [h2, h1]
  show correctorClock eta ((projIcc 0 h hh ((clockInverseNode h eta hh σ : Icc 0 h) : ℝ) : Icc 0 h) : ℝ) = σ.1
  rw [h3, correctorClock_inverseClock heta σ.2.1]


/-- The baseline coordinate path of a physical path `Zp` for the label `ℓ`:
`(√(2η))⁻¹ e^{ητ}(Z_τ - G_τ)` at the physical time `τ` of the clock time `σ`. -/
def baselinePath (ℓ : H) (Zp : VectorPath 0 h ι) : VectorPath 0 (correctorClock eta h) ι :=
  ⟨fun σ => (Real.sqrt (2 * eta))⁻¹ • (Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)) •
      (Zp (clockInverseNode h eta hh σ) -
        correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + (clockInverseNode h eta hh σ : ℝ)))),
    by
      have hc := continuous_clockInverseNode h eta heta hh
      have hg : Continuous fun u : ℝ => correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u) :=
        (continuous_correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ)).comp (by fun_prop)
      have hA : Continuous fun σ : Icc 0 (correctorClock eta h) =>
          Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp hc))
      have hB : Continuous fun σ : Icc 0 (correctorClock eta h) =>
          Zp (clockInverseNode h eta hh σ) - correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ)
            (s + (clockInverseNode h eta hh σ : ℝ)) :=
        (Zp.continuous.comp hc).sub (hg.comp (continuous_subtype_val.comp hc))
      exact (hA.smul hB).const_smul (Real.sqrt (2 * eta))⁻¹⟩

/-- The inverse of the physical coordinate map: from `(label, physical path)` to the baseline coordinates of the
corrector tilt. -/
def physicalToBaseline (p : H × VectorPath 0 h ι) : H × VectorPath 0 (correctorClock eta h) ι :=
  (p.1, baselinePath hJ s h eta z m stored heta hh p.1 p.2)

include hz hm hp in
theorem measurable_physicalToBaseline :
    Measurable (physicalToBaseline hJ s h eta z m stored heta hh) := by
  refine measurable_fst.prodMk ?_
  apply ContinuousMap.measurable_iff_eval.mpr
  intro σ
  have hτ : Measurable (fun p : H × VectorPath 0 h ι => (clockInverseNode h eta hh σ : ℝ)) :=
    measurable_const
  have h1 : Measurable (fun p : H × VectorPath 0 h ι => p.2 (clockInverseNode h eta hh σ)) :=
    (ContinuousMap.measurable_eval _).comp measurable_snd
  have h2 : Measurable (fun p : H × VectorPath 0 h ι =>
      correctorGuide hJ s h eta (z p.1) (m p.1) (stored p.1)
        (s + (clockInverseNode h eta hh σ : ℝ))) :=
    measurable_correctorGuide hJ s h eta (hz.comp measurable_fst) (hm.comp measurable_fst)
      (hp.comp measurable_fst) (hτ.const_add s)
  exact (((h1.sub h2).const_smul (Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)))).const_smul (Real.sqrt (2 * eta))⁻¹)

include heta in
/-- The baseline coordinates are recovered from the physical coordinates. -/
theorem physicalToBaseline_physicalCoordinates (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    physicalToBaseline hJ s h eta z m stored heta hh
      (physicalCoordinates hJ s h eta z m stored heta hh ω) = ω := by
  refine Prod.ext rfl ?_
  apply ContinuousMap.ext
  intro σ
  have hn := physicalClockNode_clockInverseNode h eta heta hh σ
  change (Real.sqrt (2 * eta))⁻¹ • (Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)) •
      (physicalState hJ s h eta z m stored heta hh ω (clockInverseNode h eta hh σ) -
        correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + (clockInverseNode h eta hh σ : ℝ)))) = ω.2 σ
  have hs : Real.sqrt (2 * eta) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have e1 : physicalState hJ s h eta z m stored heta hh ω (clockInverseNode h eta hh σ) -
      correctorGuide hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + (clockInverseNode h eta hh σ : ℝ)) =
      Real.exp (-eta * (clockInverseNode h eta hh σ : ℝ)) •
        (correctorBrownianBaseline (H := H) (ι := ι) h eta σ ω) := by
    unfold physicalState
    rw [hn]
    abel
  have hab : Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)) *
      Real.exp (-eta * (clockInverseNode h eta hh σ : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [e1]
  simp only [correctorBrownianBaseline, brownianValue, smul_smul]
  have hc : (Real.sqrt (2 * eta))⁻¹ * (Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)) *
      (Real.exp (-eta * (clockInverseNode h eta hh σ : ℝ)) * Real.sqrt (2 * eta))) = 1 := by
    calc _ = ((Real.sqrt (2 * eta))⁻¹ * Real.sqrt (2 * eta)) *
          (Real.exp (eta * (clockInverseNode h eta hh σ : ℝ)) *
            Real.exp (-eta * (clockInverseNode h eta hh σ : ℝ))) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs, hab, one_mul]
  rw [hc, one_smul]

/-- The exact reverse diffusion in the baseline (clock) coordinates of the corrector tilt. -/
def exactBaselineLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    Measure (H × VectorPath 0 (correctorClock eta h) ι) :=
  (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ).map
    (physicalToBaseline hJ s h eta z m stored heta hh)

instance instIsProbabilityMeasureExactBaselineLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ) := by
  unfold exactBaselineLaw
  infer_instance

include hz hm hp in
theorem isProbabilityMeasure_exactBaselineLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ) := by
  have := isProbabilityMeasure_exactPhysicalLaw s h eta z prior hD hmom heta hh hz hab μ
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_physicalToBaseline hJ s h eta z m stored heta hh hz hm hp).aemeasurable).mpr inferInstance


/-- The corrector tilt is a probability measure (instance for general `ι`). -/
instance instIsProbabilityMeasureAuxiliaryTiltGen (μ : Measure H) [IsProbabilityMeasure μ]
    {R : ℝ} {hR : 0 ≤ R} {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {hscore : Measurable (Function.uncurry score)} :
    IsProbabilityMeasure (auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ) :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ

variable (hscore : Measurable (Function.uncurry (exactVarianceScore prior)))

include hz in
/-- The exit function is finite, so the probability that it exceeds `R + n` tends to `0`. -/
theorem tendsto_exit_tail (AM rho : ℝ) (μ : Measure H) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => (μ.prod (vectorPathLaw hh ι)).real
      {p | R + n < exitFunction h eta z AM rho p}) atTop (𝓝 0) := by
  set ν := μ.prod (vectorPathLaw hh ι) with hν
  let A : ℕ → Set (H × VectorPath 0 h ι) := fun n => {p | R + n < exitFunction h eta z AM rho p}
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt measurable_const (measurable_exitFunction h eta z hz AM rho)
  have hanti : Antitone A := by
    intro a b hab p hp
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact lt_of_le_of_lt (show R + (a : ℝ) ≤ R + (b : ℝ) by linarith) hp
  have hempty : (⋂ n, A n) = ∅ := by
    ext p
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt (exitFunction h eta z AM rho p - R)
    exact ⟨n, not_lt.mpr (show exitFunction h eta z AM rho p ≤ R + (n : ℝ) by linarith)⟩
  have := tendsto_measure_iInter_atTop (μ := ν) (s := A) (fun n => (hAm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at this
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  simpa [measureReal_def, Function.comp_def, A] using h2

include hD hmom hz hm hp hscore hR in
/-- **`hlim` of Claim A**: the total variation limit of the exact clipped corrector diffusions `Q*_{R+n}` is
the exact reverse diffusion `exactBaselineLaw`, in the baseline coordinates of the corrector tilt. -/
theorem tendsto_tv_exactBaselineLaw (hab : s ≤ s + h) (AM : ℝ)
    (hAM : ∀ ℓ, ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + τ)‖ ≤ AM)
    (μ : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ)]
    [IsProbabilityMeasure (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ)] :
    Tendsto (fun n : ℕ => SqrtDiffusion.totalVariationDistance
      (auxiliaryTilt hJ s h eta (R + n) z m stored (exactVarianceScore prior) heta hh
        (add_nonneg hR (Nat.cast_nonneg n)) hz hm hp hscore μ)
      (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => SqrtDiffusion.totalVariationDistance_nonneg _ _) (fun n => ?_)
    (tendsto_exit_tail h eta R z hh hz (AM) (signalGrowthRadius (s + h) D) μ)
  have hRn : (0 : ℝ) ≤ R + n := add_nonneg hR (Nat.cast_nonneg n)
  have hid : auxiliaryTilt hJ s h eta (R + n) z m stored (exactVarianceScore prior) heta hh hRn hz hm hp hscore μ =
      (clippedPhysicalLaw hJ s h eta (R + n) z m stored prior heta hh hRn hz hm hp hscore μ).map
        (physicalToBaseline hJ s h eta z m stored heta hh) := by
    unfold clippedPhysicalLaw
    rw [Measure.map_map (measurable_physicalToBaseline hJ s h eta z m stored heta hh hz hm hp)
      (measurable_physicalCoordinates hJ s h eta z m stored heta hh hz hm hp)]
    have : physicalToBaseline hJ s h eta z m stored heta hh ∘
        physicalCoordinates hJ s h eta z m stored heta hh = id := by
      funext ω
      exact physicalToBaseline_physicalCoordinates hJ s h eta z m stored heta hh ω
    rw [this, Measure.map_id]
  have hbound := totalVariation_clipped_exact_le hJ s h eta (R + n) z m stored prior hD hmom heta hh hRn hz hm hp
    hscore hab AM hAM μ
  have hmap := SqrtDiffusion.totalVariationDistance_map_le
    (clippedPhysicalLaw hJ s h eta (R + n) z m stored prior heta hh hRn hz hm hp hscore μ)
    (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ)
    (physicalToBaseline hJ s h eta z m stored heta hh)
    (measurable_physicalToBaseline hJ s h eta z m stored heta hh hz hm hp)
  refine le_trans (le_of_eq ?_) (hmap.trans hbound)
  congr 1

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
