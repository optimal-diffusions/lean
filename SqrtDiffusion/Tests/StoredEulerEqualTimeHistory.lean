import SqrtDiffusion.Tests.MeanDisplacementHistory
import SqrtDiffusion.Tests.EqualTimeShiftGeometry

/-! # Equal-time test with an actual stored Euler estimate

Only the auxiliary estimate is newly drawn. Its vector error is derived from
the original two-stage history theorem; the stored Euler error is an explicit
earlier-history restriction. Original posterior/query/score guards are retained.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- Every original input of the genuine two-stage vector-estimate theorem. -/
structure CoarseEstimateHistoryConditions (μ : Measure H) (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (barX Δ : H → E) : Prop where
  hfield : Measurable (Function.uncurry field)
  ha : 0 < a
  hp : 2 ≤ p
  hc : 0 < c
  hK : 1 ≤ K
  hD : 2 * K / c ≤ D
  hTail : 1 < κTail
  hsmall : a * p * D ≤ 1 / 32
  hR : 0 ≤ R
  hlikelihood : a * p * R ^ 2 ≤ 1 / 4
  hcut : 8 * K / c ≤ R ^ 2
  hradius : κTail * Oracle.anchorErrorScale a p D ≤ R / 4
  hraw : Oracle.queryScale a * δ0 ≤ R / 4
  hδ0 : 0 < δ0
  hδ1 : 0 < δ1
  hLret : 0 < Lret
  hcRet : 0 < cRet
  hCnom : 0 ≤ Cnom
  hT : 0 ≤ T
  hBshift : 0 ≤ Bshift
  heps0 : 0 ≤ eps0
  heps1 : 0 ≤ eps1
  hbarX : Measurable barX
  hΔ : Measurable Δ
  hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
    (barX h + Δ h - Channel.posteriorMean prior u (barX h + Δ h))
    (Channel.posteriorFluctuation prior u (barX h + Δ h) y))) (Channel.posterior prior u (barX h + Δ h))
  hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c * Posterior.matchedMeanStatistic
    (barX h + Δ h - Channel.posteriorMean prior u (barX h + Δ h))
    (Channel.posteriorFluctuation prior u (barX h + Δ h) y)) ∂Channel.posterior prior u (barX h + Δ h)) ≤ Real.exp K
  hanchorShift : ∀ᵐ h ∂μ, ‖Δ h‖ ^ 2 / a ≤ cRet / Lret
  htrace : ∀ᵐ h ∂μ, a * Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T
  hshift : ∀ᵐ h ∂μ, ‖Channel.posteriorMean prior u (barX h + Δ h) - Channel.posteriorMean prior u (barX h)‖ ≤ Bshift
  hnum : ∀ᵐ h ∂μ, 2 * ‖Δ h‖ ^ 2 / a + 2 * a * (R / 2 + Bshift) ^ 2 ≤ cRet / Lret
  hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u
  hint0 : Integrable (fun y => ‖meanHistoryScoreError prior field (u - Real.log (Oracle.queryScale a)) y‖ ^ 2)
    (Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)))
  herr0 : (∫ y, ‖meanHistoryScoreError prior field (u - Real.log (Oracle.queryScale a)) y‖ ^ 2
    ∂Channel.outputLaw prior (u - Real.log (Oracle.queryScale a))) ≤ eps0
  hint1 : Integrable (fun y => ‖meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a)) y‖ ^ 2)
    (Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)))
  herr1 : (∫ y, ‖meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a)) y‖ ^ 2
    ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a))) ≤ eps1

def storedEulerEqualTimeErrorBudget (μ : Measure H) (p κTail Lret cRet Cnom T eps0 eps1 δ0 δ1 : ℝ) : ℝ≥0∞ :=
  2 * μ univ * (ENNReal.ofReal κTail) ^ (-p) + 2 * μ univ * ENNReal.ofReal (Real.exp (-Lret / (2 * cRet))) +
    ENNReal.ofReal (Cnom * Real.exp (1 + cRet / (2 * Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0 ^ 2) +
    ENNReal.ofReal (Cnom * Real.exp (1 + cRet / (2 * Lret) + T / 2)) * ENNReal.ofReal eps1 / ENNReal.ofReal (δ1 ^ 2)

def storedEulerAuxiliaryVectorBudget (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c R κTail δ1 : ℝ) (xAux : E) : ℝ :=
  κTail * Oracle.likelihoodErrorScale prior u a p c R xAux + (Oracle.queryScale a)⁻¹ * δ1

def storedEulerEqualTimeStatistic (field : ℝ → E → E) (u a : ℝ)
    (barX Δ xEuler mEuler : H → E) (q : H × (E × E)) : ℝ :=
  equalTimeEstimateStatistic (barX q.1 + Δ q.1) (xEuler q.1)
    (Oracle.coarseEstimate field u a (barX q.1 + Δ q.1) q.2.1 q.2.2) (mEuler q.1)

def storedEulerEqualTimeJeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (barX Δ xEuler : H → E) (q : H × (E × E)) : ℝ :=
  (jeffreysDiv (Channel.posterior prior u (barX q.1 + Δ q.1)) (Channel.posterior prior u (xEuler q.1))).toReal

lemma measurable_storedEulerEqualTimeStatistic (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a : ℝ) (barX Δ xEuler mEuler : H → E)
    (hb : Measurable barX) (hΔ : Measurable Δ) (he : Measurable xEuler) (hm : Measurable mEuler) :
    Measurable (storedEulerEqualTimeStatistic field u a barX Δ xEuler mEuler) := by
  have haux := measurable_meanHistoryCoarseEstimate field hf u a (fun h => barX h + Δ h) (hb.add hΔ)
  unfold storedEulerEqualTimeStatistic equalTimeEstimateStatistic
  exact (((hb.comp measurable_fst).add (hΔ.comp measurable_fst)).sub (he.comp measurable_fst)).inner
    (haux.sub (hm.comp measurable_fst))

lemma measurable_storedEulerEqualTimeJeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (barX Δ xEuler : H → E)
    (hb : Measurable barX) (hΔ : Measurable Δ) (he : Measurable xEuler) :
    Measurable (storedEulerEqualTimeJeffreys prior u barX Δ xEuler) := by
  have haux : Measurable (fun q : H × (E × E) => barX q.1 + Δ q.1) :=
    (hb.comp measurable_fst).add (hΔ.comp measurable_fst)
  have hEuler : Measurable (fun q : H × (E × E) => xEuler q.1) := he.comp measurable_fst
  have hma := (Oracle.measurable_posteriorMean prior).comp ((measurable_const (a := u)).prodMk haux)
  have hme := (Oracle.measurable_posteriorMean prior).comp ((measurable_const (a := u)).prodMk hEuler)
  unfold storedEulerEqualTimeJeffreys
  simp_rw [toReal_jeffreys_equalTime]
  exact (haux.sub hEuler).inner (hma.sub hme)

/-- This adapter calls the genuine vector theorem with every original input. -/
theorem CoarseEstimateHistoryConditions.vector_probability
    {μ : Measure H} [IsFiniteMeasure μ] {prior : Measure E} [IsProbabilityMeasure prior]
    {field : ℝ → E → E} {u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 : ℝ}
    {barX Δ : H → E}
    (data : CoarseEstimateHistoryConditions μ prior field u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 barX Δ) :
    (μ.prod ((γ).prod γ)) (meanHistoryCoarseEstimateBad prior field u a p c R κTail δ1 (fun h => barX h + Δ h)) ≤
      storedEulerEqualTimeErrorBudget μ p κTail Lret cRet Cnom T eps0 eps1 δ0 δ1 :=
  meanHistoryCoarseEstimate_error_probability_le μ prior field data.hfield
    u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1
    data.ha data.hp data.hc data.hK data.hD data.hTail data.hsmall data.hR
    data.hlikelihood data.hcut data.hradius data.hraw data.hδ0 data.hδ1 data.hLret data.hcRet
    data.hCnom data.hT data.hBshift barX Δ data.hbarX data.hΔ data.hexp data.hbound
    data.hanchorShift data.htrace data.hshift data.hnum data.hnom data.hint0 data.herr0 data.hint1 data.herr1

/-- Both actual tolerant decisions consume the stored Euler estimate and one new auxiliary pair. -/
theorem storedEulerEqualTime_falseDecision_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (barX Δ xEuler mEuler : H → E)
    (data : CoarseEstimateHistoryConditions μ prior field u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 barX Δ)
    (he : Measurable xEuler) (hme : Measurable mEuler)
    (Eold κ ell : ℝ) (_hEold : 0 ≤ Eold) (_hκ : 0 < κ) (_hell : 0 ≤ ell)
    (hold : ∀ᵐ h ∂μ, ‖mEuler h - Channel.posteriorMean prior u (xEuler h)‖ ≤ Eold)
    (hmargin : ∀ᵐ h ∂μ, ‖barX h + Δ h - xEuler h‖ *
      (Eold + storedEulerAuxiliaryVectorBudget prior u a p c R κTail δ1 (barX h + Δ h)) ≤ κ * ell / 2) :
    (μ.prod ((γ).prod γ)) (falseDecision
      (storedEulerEqualTimeStatistic field u a barX Δ xEuler mEuler)
      (storedEulerEqualTimeJeffreys prior u barX Δ xEuler) κ ell (κ / 2) (3 * κ / 2)) ≤
      storedEulerEqualTimeErrorBudget μ p κTail Lret cRet Cnom T eps0 eps1 δ0 δ1 := by
  have hstat := measurable_storedEulerEqualTimeStatistic field data.hfield u a barX Δ xEuler mEuler data.hbarX data.hΔ he hme
  have htarget := measurable_storedEulerEqualTimeJeffreys prior u barX Δ xEuler data.hbarX data.hΔ he
  have _hfalseMeas := measurableSet_falseDecision hstat htarget κ ell (κ / 2) (3 * κ / 2)
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (γ).prod γ)
  have hsub : falseDecision
      (storedEulerEqualTimeStatistic field u a barX Δ xEuler mEuler)
      (storedEulerEqualTimeJeffreys prior u barX Δ xEuler) κ ell (κ / 2) (3 * κ / 2) ≤ᵐ[μ.prod ((γ).prod γ)]
      meanHistoryCoarseEstimateBad prior field u a p c R κTail δ1 (fun h => barX h + Δ h) := by
    filter_upwards [hproj.ae hold, hproj.ae hmargin] with q ho hmar
    intro hfalse
    by_contra hgood
    have hcurrent : ‖Oracle.coarseEstimate field u a (barX q.1 + Δ q.1) q.2.1 q.2.2 -
        Channel.posteriorMean prior u (barX q.1 + Δ q.1)‖ ≤
        storedEulerAuxiliaryVectorBudget prior u a p c R κTail δ1 (barX q.1 + Δ q.1) := le_of_not_gt hgood
    have herr := equalTimeEstimateStatistic_error_le_of_bounds prior u (barX q.1 + Δ q.1) (xEuler q.1)
      (Oracle.coarseEstimate field u a (barX q.1 + Δ q.1) q.2.1 q.2.2) (mEuler q.1)
      (storedEulerAuxiliaryVectorBudget prior u a p c R κTail δ1 (barX q.1 + Δ q.1)) Eold (κ / 2) ell hcurrent ho
      (by convert hmar using 1 <;> ring)
    have hdec := soundness_completeness_of_error
      (storedEulerEqualTimeStatistic field u a barX Δ xEuler mEuler q)
      (storedEulerEqualTimeJeffreys prior u barX Δ xEuler q) κ ell (κ / 2) (3 * κ / 2) ((κ / 2) * ell)
      herr (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
    rcases hfalse with hs | hc'
    · exact (not_lt_of_ge (hdec.1 hs.1)) hs.2
    · exact (not_lt_of_ge (hdec.2 hc'.2)) hc'.1
  exact (measure_mono_ae hsub).trans data.vector_probability

/-- Virtual reference Jeffreys and both original shift packages derive actual equal-time acceptance.
The only fresh probability comes from the actual auxiliary vector estimate.
-/
theorem storedEulerEqualTime_virtual_rejection_probability_le
    (μ : Measure H) [IsFiniteMeasure μ] (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (barX Δ barY ΔY mEuler : H → E)
    (data : CoarseEstimateHistoryConditions μ prior field u a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 barX Δ)
    (hy : Measurable barY) (hΔY : Measurable ΔY) (hme : Measurable mEuler)
    (Eold κ ell cX KX RX cY KY RY Lgeom r Daux ε : ℝ)
    (_hEold : 0 ≤ Eold) (_hκ : 0 < κ) (_hell : 0 ≤ ell)
    (hold : ∀ᵐ h ∂μ, ‖mEuler h - Channel.posteriorMean prior u (barY h + ΔY h)‖ ≤ Eold)
    (hmargin : ∀ᵐ h ∂μ, ‖barX h + Δ h - (barY h + ΔY h)‖ *
      (Eold + storedEulerAuxiliaryVectorBudget prior u a p c R κTail δ1 (barX h + Δ h)) ≤ κ * ell / 2)
    (hX : ∀ᵐ h ∂μ, SpatialShiftConditions prior u cX KX RX Lgeom (barX h) (Δ h))
    (hY : ∀ᵐ h ∂μ, SpatialShiftConditions prior u cY KY RY Lgeom (barY h) (ΔY h))
    (hr : 0 ≤ r) (hDaux : 0 ≤ Daux) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (hΔx : ∀ᵐ h ∂μ, ‖Δ h‖ ≤ r) (hΔy : ∀ᵐ h ∂μ, ‖ΔY h‖ ≤ r)
    (hxy : ∀ᵐ h ∂μ, ‖barX h - barY h‖ ≤ Daux)
    (hJref : ∀ᵐ h ∂μ, jeffreysDiv (Channel.posterior prior u (barX h)) (Channel.posterior prior u (barY h)) ≤ ENNReal.ofReal ε)
    (hchangeMargin : 2 * r * Real.sqrt (8 * Lgeom * ε) + 6 * Lgeom * r * (Daux + 2 * r) ≤ ε)
    (hvirtualMargin : 2 * ε ≤ κ * ell / 2) :
    (μ.prod ((γ).prod γ)) {q | κ * ell <
      storedEulerEqualTimeStatistic field u a barX Δ (fun h => barY h + ΔY h) mEuler q} ≤
      storedEulerEqualTimeErrorBudget μ p κTail Lret cRet Cnom T eps0 eps1 δ0 δ1 := by
  have hstat := measurable_storedEulerEqualTimeStatistic field data.hfield u a barX Δ
    (fun h => barY h + ΔY h) mEuler data.hbarX data.hΔ (hy.add hΔY) hme
  have _hrejectMeas := measurableSet_lt (measurable_const (a := κ * ell)) hstat
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (γ).prod γ)
  have hsub : {q : H × (E × E) | κ * ell <
      storedEulerEqualTimeStatistic field u a barX Δ (fun h => barY h + ΔY h) mEuler q} ≤ᵐ[μ.prod ((γ).prod γ)]
      meanHistoryCoarseEstimateBad prior field u a p c R κTail δ1 (fun h => barX h + Δ h) := by
    filter_upwards [hproj.ae hold, hproj.ae hmargin, hproj.ae hX, hproj.ae hY,
      hproj.ae hΔx, hproj.ae hΔy, hproj.ae hxy, hproj.ae hJref] with q ho hmar hsx hsy hdx hdy hdist hj
    intro hrejected
    by_contra hgood
    have hcurrent : ‖Oracle.coarseEstimate field u a (barX q.1 + Δ q.1) q.2.1 q.2.2 -
        Channel.posteriorMean prior u (barX q.1 + Δ q.1)‖ ≤
        storedEulerAuxiliaryVectorBudget prior u a p c R κTail δ1 (barX q.1 + Δ q.1) := le_of_not_gt hgood
    have hJ := (equalTimeTwoShift_jeffreys_le_two prior u cX KX RX cY KY RY Lgeom r Daux ε
      (barX q.1) (barY q.1) (Δ q.1) (ΔY q.1) hsx hsy hr hDaux hε hsmall hdx hdy hdist hj hchangeMargin).trans hvirtualMargin
    have herr := equalTimeEstimateStatistic_error_le_of_bounds prior u (barX q.1 + Δ q.1) (barY q.1 + ΔY q.1)
      (Oracle.coarseEstimate field u a (barX q.1 + Δ q.1) q.2.1 q.2.2) (mEuler q.1)
      (storedEulerAuxiliaryVectorBudget prior u a p c R κTail δ1 (barX q.1 + Δ q.1)) Eold (κ / 2) ell hcurrent ho
      (by convert hmar using 1 <;> ring)
    have hupper := (abs_le.mp herr).2
    change κ * ell < equalTimeEstimateStatistic (barX q.1 + Δ q.1) (barY q.1 + ΔY q.1)
      (Oracle.coarseEstimate field u a (barX q.1 + Δ q.1) q.2.1 q.2.2) (mEuler q.1) at hrejected
    linarith only [hJ, hupper, hrejected]
  exact (measure_mono_ae hsub).trans data.vector_probability

end SqrtDiffusion.Tests
