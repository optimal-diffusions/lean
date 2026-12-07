import SqrtDiffusion.Tests.MeanEstimateHistory
import SqrtDiffusion.Tests.NonMixedShiftGeometry

/-! # Fine posterior mean estimates under earlier histories

All events below live on the original history times one fresh Gaussian.
The fine execution returns its anchor and performs one score evaluation.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def fineHistoryEstimateBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p D κ δ0 : ℝ) (x : H → E) : Set (H×E) :=
  {q | κ*Oracle.anchorErrorScale a p D+Oracle.queryScale a*δ0 <
    ‖meanHistoryAnchor field u a x q-Channel.posteriorMean prior u (x q.1)‖}

def fineHistoryRadiusBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a R : ℝ) (x : H → E) : Set (H×E) :=
  {q | R/2 < ‖meanHistoryAnchor field u a x q-Channel.posteriorMean prior u (x q.1)‖}

lemma measurableSet_fineHistoryEstimateBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a p D κ δ0 : ℝ) (x : H → E) (hx : Measurable x) :
    MeasurableSet (fineHistoryEstimateBad prior field u a p D κ δ0 x) := by
  have hm : Measurable (fun q : H×E => Channel.posteriorMean prior u (x q.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  exact measurableSet_lt measurable_const ((measurable_meanHistoryAnchor field hf u a x hx).sub hm).norm

lemma measurableSet_fineHistoryRadiusBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a R : ℝ) (x : H → E) (hx : Measurable x) :
    MeasurableSet (fineHistoryRadiusBad prior field u a R x) := by
  have hm : Measurable (fun q : H×E => Channel.posteriorMean prior u (x q.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  exact measurableSet_lt measurable_const ((measurable_meanHistoryAnchor field hf u a x hx).sub hm).norm

omit [MeasurableSpace H] in
lemma fineHistoryRadiusBad_subset (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p D R κ δ0 : ℝ) (x : H → E)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4)
    (hraw : Oracle.queryScale a*δ0 ≤ R/4) :
    fineHistoryRadiusBad prior field u a R x ⊆ fineHistoryEstimateBad prior field u a p D κ δ0 x := by
  intro q hq
  change κ*Oracle.anchorErrorScale a p D+Oracle.queryScale a*δ0 < _
  change R/2 < _ at hq
  linarith

/-- The actual fine Gaussian exception is integrated once, without a second draw. -/
theorem fineHistoryGaussianBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p c K D R κ δ0 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*K/c ≤ D)
    (hκ : 1 < κ) (hsmall : a*p*D ≤ 1/32)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (x : H → E) (hx : Measurable x)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c*Posterior.matchedMeanStatistic
      (x h-Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y)))
      (Channel.posterior prior u (x h)))
    (hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c*Posterior.matchedMeanStatistic
      (x h-Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y))
      ∂Channel.posterior prior u (x h)) ≤ Real.exp K) :
    (μ.prod γ) (meanHistoryAnchorGaussianBad prior u a p D κ x) ≤ μ univ*(ENNReal.ofReal κ)^(-p) := by
  rw [Measure.prod_apply (measurableSet_meanHistoryAnchorGaussianBad prior u a p D κ x hx)]
  calc
    _ ≤ ∫⁻ _ : H, (ENNReal.ofReal κ)^(-p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hexp,hbound] with h he hm
      exact (Oracle.fine_prescribed_estimate_accuracy prior u a p c K D R κ δ0
        ha hp hc hK hD hκ hsmall hradius hraw (x h) field he hm).2.1
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

/-- The genuine single-draw vector and radius failure bounds under the original
finite history law. No computed-point accuracy or query domination is an input. -/
theorem fineHistoryEstimate_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a p c K D R κ δ0 Lret cRet Cnom eps0 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*K/c ≤ D)
    (hκ : 1 < κ) (hsmall : a*p*D ≤ 1/32)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (hδ0 : 0 < δ0) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c*Posterior.matchedMeanStatistic
      (barX h+Δ h-Channel.posteriorMean prior u (barX h+Δ h))
      (Channel.posteriorFluctuation prior u (barX h+Δ h) y))) (Channel.posterior prior u (barX h+Δ h)))
    (hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c*Posterior.matchedMeanStatistic
      (barX h+Δ h-Channel.posteriorMean prior u (barX h+Δ h))
      (Channel.posteriorFluctuation prior u (barX h+Δ h) y)) ∂Channel.posterior prior u (barX h+Δ h)) ≤ Real.exp K)
    (hdisp : ∀ᵐ h ∂μ, ‖Δ h‖^2/a ≤ cRet/Lret)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hint : Integrable (fun y => ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))))
    (_heps : 0 ≤ eps0)
    (herr : (∫ y, ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))) ≤ eps0) :
    (μ.prod γ) (fineHistoryEstimateBad prior field u a p D κ δ0 (fun h => barX h+Δ h)) ≤
      μ univ*(ENNReal.ofReal κ)^(-p)+μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet)))+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)))*ENNReal.ofReal eps0/ENNReal.ofReal (δ0^2) ∧
    (μ.prod γ) (fineHistoryRadiusBad prior field u a R (fun h => barX h+Δ h)) ≤
      μ univ*(ENNReal.ofReal κ)^(-p)+μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet)))+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)))*ENNReal.ofReal eps0/ENNReal.ofReal (δ0^2) := by
  let x := fun h => barX h+Δ h
  let G := meanHistoryAnchorGaussianBad prior u a p D κ x
  let A := Oracle.anchorQueryRetention a Δ
  let S := meanHistoryAnchorScoreBad prior field u a δ0 x
  have hA := Oracle.measurableSet_anchorQueryRetention a Δ hΔ
  have hG := fineHistoryGaussianBad_probability_le μ prior field u a p c K D R κ δ0
    ha hp hc hK hD hκ hsmall hradius hraw x (hb.add hΔ) hexp hbound
  have hret := Oracle.anchor_query_exception_mass μ a Lret cRet ha hLret hcRet Δ hΔ hdisp
  have hscore := meanHistoryAnchorScoreBad_probability_le μ prior field hf u a Lret cRet Cnom eps0 δ0
    ha hLret hcRet hCnom hδ0 barX Δ hb hΔ hdisp hnom hint herr
  rw [Measure.restrict_apply' hA] at hscore
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ)
  have hsub : fineHistoryEstimateBad prior field u a p D κ δ0 x ≤ᵐ[μ.prod γ] G ∪ (Aᶜ ∪ (S ∩ A)) := by
    filter_upwards [hproj.ae hexp,hproj.ae hbound] with q he hm
    intro hbad
    by_cases hg : q ∈ G
    · exact Or.inl hg
    right
    by_cases hn : q ∉ A
    · exact Or.inl hn
    right
    have ha' : q ∈ A := Classical.not_not.mp hn
    by_contra hs
    have hscore' : Oracle.anchorScoreError prior field u a (x q.1) q.2 ≤ δ0 := by
      apply le_of_not_gt
      intro h
      exact hs ⟨h,ha'⟩
    have hacc := (Oracle.fine_prescribed_estimate_accuracy prior u a p c K D R κ δ0
      ha hp hc hK hD hκ hsmall hradius hraw (x q.1) field he hm).2.2 q.2 hg hscore'
    exact (not_lt_of_ge hacc.1) hbad
  have hu := (measure_union_le G (Aᶜ ∪ (S ∩ A))).trans
    (add_le_add hG ((measure_union_le Aᶜ (S ∩ A)).trans (add_le_add hret hscore)))
  have hv := ((measure_mono_ae hsub).trans hu).trans_eq (add_assoc _ _ _).symm
  exact ⟨hv,(measure_mono (fineHistoryRadiusBad_subset prior field u a p D R κ δ0 x hradius hraw)).trans hv⟩

omit [Fintype ι] [MeasurableSpace H] in
/-- Literal fine execution uses the anchor and one evaluation, for every unused
second argument; its probability space remains `H × E`. -/
theorem fineHistory_run_value_count (field : ℝ → E → E) (u a : ℝ) (x : H → E)
    (unused : H×E → E) (q : H×E) :
    (Oracle.runEstimate .fine field u a (x q.1) q.2 (unused q)).value = meanHistoryAnchor field u a x q ∧
    (Oracle.runEstimate .fine field u a (x q.1) q.2 (unused q)).evaluations.length = 1 :=
  ⟨Oracle.runEstimate_fine_value _ _ _ _ _ _,Oracle.runEstimate_fine_count _ _ _ _ _ _⟩

omit [MeasurableSpace H] in
theorem fineHistory_run_error_event (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p D κ δ0 : ℝ) (x : H → E) (unused : H×E → E) :
    {q : H×E | κ*Oracle.anchorErrorScale a p D+Oracle.queryScale a*δ0 <
      ‖(Oracle.runEstimate .fine field u a (x q.1) q.2 (unused q)).value-
        Channel.posteriorMean prior u (x q.1)‖} = fineHistoryEstimateBad prior field u a p D κ δ0 x := by
  ext q
  rfl

/-- Original reference-posterior conditions derive the computed-point moment
premise and the same fine vector/radius probability bounds. -/
theorem fineHistoryEstimate_probability_le_of_spatialShift (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a p c K D R Rgeom Lgeom κ δ0 Lret cRet Cnom eps0 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*((17+c)*K)/(c/6) ≤ D)
    (hκ : 1 < κ) (hsmall : a*p*D ≤ 1/32)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (hδ0 : 0 < δ0) (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hshift : ∀ᵐ h ∂μ, SpatialShiftConditions prior u c K Rgeom Lgeom (barX h) (Δ h))
    (hdisp : ∀ᵐ h ∂μ, ‖Δ h‖^2/a ≤ cRet/Lret)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hint : Integrable (fun y => ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))))
    (heps : 0 ≤ eps0)
    (herr : (∫ y, ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))) ≤ eps0) :
    (μ.prod γ) (fineHistoryEstimateBad prior field u a p D κ δ0 (fun h => barX h+Δ h)) ≤
      μ univ*(ENNReal.ofReal κ)^(-p)+μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet)))+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)))*ENNReal.ofReal eps0/ENNReal.ofReal (δ0^2) ∧
    (μ.prod γ) (fineHistoryRadiusBad prior field u a R (fun h => barX h+Δ h)) ≤
      μ univ*(ENNReal.ofReal κ)^(-p)+μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet)))+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)))*ENNReal.ofReal eps0/ENNReal.ofReal (δ0^2) := by
  have hc' : 0 < c/6 := by positivity
  have hK' : 1 ≤ (17+c)*K := by nlinarith
  have he := hshift.mono fun h hh => (spatialShift_actual_control prior u c K Rgeom Lgeom (barX h) (Δ h) hh).1
  have hm := hshift.mono fun h hh => (spatialShift_actual_control prior u c K Rgeom Lgeom (barX h) (Δ h) hh).2.1
  exact fineHistoryEstimate_probability_le μ prior field hf u a p (c/6) ((17+c)*K) D R κ δ0 Lret cRet Cnom eps0
    ha hp hc' hK' hD hκ hsmall hradius hraw hδ0 hLret hcRet hCnom barX Δ hb hΔ he hm hdisp hnom hint heps herr

end SqrtDiffusion.Tests
