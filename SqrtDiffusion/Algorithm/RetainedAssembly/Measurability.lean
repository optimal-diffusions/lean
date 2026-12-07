import SqrtDiffusion.Algorithm.RetainedAssembly.KLCertificate
import SqrtDiffusion.Algorithm.Execution.NominalMomentEvent
import SqrtDiffusion.Tests.ExactTestHistoryMeasurability

/-!
# Measurability of the certificate maps of the retained comparison (task N1, measurable good set)

The maps `w ↦ (covariance, exponential moment, mean offset, Jeffreys divergence, KL divergence)` of
posteriors at measurable points are measurable, so the good sets built from them are measurable.  The
exponential moment event and the covariance/Jeffreys events follow the pattern of
`measurableSet_coarseCanonicalMomentPrefix` and `measurableSet_coarseVirtualCovJeffreysPrefix`
(`Algorithm/Execution/CoarseVirtualPrefixPredicates.lean`), whose building blocks are private there and are
reproved here for general measurable points.  The KL divergence between two posteriors is new:
`approxAsm_measurable_toReal_klDiv` writes it as the finite integral formula
`toReal_klDiv_posterior_pair` and applies the measurability of kernel integrals
(`StronglyMeasurable.integral_kernel_prod_right'`) to the kernel `w ↦ ν_{s, z(w)}`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

section Measurability

variable {ι : Type*} [Fintype ι] {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem approxAsm_measurable_posteriorMean (u : ℝ) {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) :
    Measurable (fun w => Channel.posteriorMean prior u (x w)) :=
  (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk hx)

/-- `w ↦ |C_u(x(w))|_F` is measurable. -/
theorem approxAsm_measurable_covFrob (u : ℝ) {x : H → EuclideanSpace ℝ ι} (hx : Measurable x) :
    Measurable (fun w => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x w)))) := by
  unfold frobeniusSq
  exact (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    (Tests.measurable_historyChannelCovarianceEntry prior (fun _ => u) x measurable_const hx i
      j).pow_const 2))).sqrt

/-- The event `{w | PosteriorExpMoment prior u (x w) (1/32) D}` is measurable. -/
theorem approxAsm_measurableSet_expMoment (u D : ℝ) {x : H → EuclideanSpace ℝ ι}
    (hx : Measurable x) : MeasurableSet {w | PosteriorExpMoment prior u (x w) (1 / 32) D} := by
  simpa only [Algorithm.Execution.NominalMomentBad, Set.preimage_ofPred_eq, Set.compl_ofPred,
    not_not] using
    (hx (Algorithm.Execution.measurableSet_nominalMomentBad_fixed prior u D)).compl

/-- `w ↦ J(ν_{u,x(w)}, ν_{u,y(w)})` is measurable. -/
theorem approxAsm_measurable_equalTimeJeffreys (u : ℝ) {x y : H → EuclideanSpace ℝ ι}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun w => jeffreysDiv (Channel.posterior prior u (x w))
      (Channel.posterior prior u (y w))) := by
  have hmx := approxAsm_measurable_posteriorMean prior u hx
  have hmy := approxAsm_measurable_posteriorMean prior u hy
  have he : (fun w => jeffreysDiv (Channel.posterior prior u (x w))
      (Channel.posterior prior u (y w))) =
      fun w => ENNReal.ofReal ⟪x w - y w,
        Channel.posteriorMean prior u (x w) - Channel.posteriorMean prior u (y w)⟫ := by
    funext w
    rw [← ENNReal.ofReal_toReal (Tests.jeffreys_equalTime_ne_top prior u _ _),
      Tests.toReal_jeffreys_equalTime]
  rw [he]
  exact ((hx.sub hy).inner (hmx.sub hmy)).ennreal_ofReal

theorem approxAsm_measurable_eulerExponent (v : ℝ) {r D U : H → EuclideanSpace ℝ ι}
    (hr : Measurable r) (hD : Measurable D) (hU : Measurable U) :
    Measurable (fun p => channelEulerExponent v (r p) (D p) (U p)) := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      channelEulerExponent v q.1 q.2.1 q.2.2) := by
    unfold channelEulerExponent
    fun_prop
  have h := hcont.measurable.comp (f := fun p => (r p, D p, U p)) (hr.prodMk (hD.prodMk hU))
  exact h

/-- **Measurability of the KL divergence between two posteriors**: for measurable `z, x : H → E`,
`w ↦ KL(ν_{s,z(w)} ‖ ν_{u,x(w)}).toReal` is measurable.  By `toReal_klDiv_posterior_pair` it equals
`−∫ Φ dν_{s,z(w)} + log ∫ e^Φ dν_{s,z(w)}` for the Euler tilt exponent `Φ`, whose parameters are
measurable in `w`. -/
theorem approxAsm_measurable_toReal_klDiv (s u : ℝ) {z x : H → EuclideanSpace ℝ ι}
    (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun w => (klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior u (x w))).toReal) := by
  let η : ProbabilityTheory.Kernel H (EuclideanSpace ℝ ι) :=
    (Channel.posteriorKernel prior).comap (fun w => (s, z w)) (measurable_const.prodMk hz)
  have hη : ∀ w, η w = Channel.posterior prior s (z w) := fun w => rfl
  have hmz := approxAsm_measurable_posteriorMean prior s hz
  have hz' : Measurable (fun p : H × EuclideanSpace ℝ ι => z p.1) := hz.comp measurable_fst
  have hx' : Measurable (fun p : H × EuclideanSpace ℝ ι => x p.1) := hx.comp measurable_fst
  have hm' : Measurable (fun p : H × EuclideanSpace ℝ ι =>
      Channel.posteriorMean prior s (z p.1)) := hmz.comp measurable_fst
  have hU : Measurable (fun p : H × EuclideanSpace ℝ ι =>
      Channel.posteriorFluctuation prior s (z p.1) p.2) :=
    (Channel.measurable_posteriorFluctuation prior).comp
      ((measurable_const.prodMk hz').prodMk measurable_snd)
  have hr : Measurable (fun p : H × EuclideanSpace ℝ ι =>
      z p.1 - Channel.posteriorMean prior s (z p.1)) := hz'.sub hm'
  have hD : Measurable (fun p : H × EuclideanSpace ℝ ι =>
      channelPosteriorPairDisplacement prior s u (z p.1) (x p.1)) := by
    unfold channelPosteriorPairDisplacement
    exact (hx'.sub hz').sub ((measurable_const (a := Real.exp (u - s) - 1)).smul hm')
  have hΦ : Measurable (fun p : H × EuclideanSpace ℝ ι =>
      channelEulerTiltExponent prior s (u - s) (z p.1)
        (channelPosteriorPairDisplacement prior s u (z p.1) (x p.1)) p.2) :=
    approxAsm_measurable_eulerExponent (Real.exp (u - s)) hr hD hU
  have h1 : Measurable (fun w => ∫ y, channelEulerTiltExponent prior s (u - s) (z w)
      (channelPosteriorPairDisplacement prior s u (z w) (x w)) y ∂Channel.posterior prior s (z w)) := by
    have := hΦ.stronglyMeasurable.integral_kernel_prod_right' (κ := η)
    simpa only [hη] using this.measurable
  have h2 : Measurable (fun w => ∫ y, Real.exp (channelEulerTiltExponent prior s (u - s) (z w)
      (channelPosteriorPairDisplacement prior s u (z w) (x w)) y) ∂Channel.posterior prior s (z w)) := by
    have := (hΦ.exp).stronglyMeasurable.integral_kernel_prod_right' (κ := η)
    simpa only [hη] using this.measurable
  have hsum : Measurable (fun w => -(∫ y, channelEulerTiltExponent prior s (u - s) (z w)
      (channelPosteriorPairDisplacement prior s u (z w) (x w)) y ∂Channel.posterior prior s (z w)) +
      Real.log (∫ y, Real.exp (channelEulerTiltExponent prior s (u - s) (z w)
        (channelPosteriorPairDisplacement prior s u (z w) (x w)) y) ∂Channel.posterior prior s (z w))) :=
    h1.neg.add h2.log
  convert hsum using 1
  funext w
  exact toReal_klDiv_posterior_pair prior s u (z w) (x w)

/-- The event `{w | KL(ν_{s,z(w)} ‖ ν_{u,x(w)}) ≤ ofReal e}` is measurable (`0 ≤ e`). -/
theorem approxAsm_measurableSet_klDiv_le (s u e : ℝ) (he : 0 ≤ e) {z x : H → EuclideanSpace ℝ ι}
    (hz : Measurable z) (hx : Measurable x) :
    MeasurableSet {w | klDiv (Channel.posterior prior s (z w)) (Channel.posterior prior u (x w)) ≤
      ENNReal.ofReal e} := by
  have h : MeasurableSet {w | (klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior u (x w))).toReal ≤ e} :=
    measurableSet_le (approxAsm_measurable_toReal_klDiv prior s u hz hx) measurable_const
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq]
  exact ENNReal.le_ofReal_iff_toReal_le (klDiv_posterior_pair_ne_top prior s u (z w) (x w)) he

end Measurability

end SqrtDiffusion.RetainedComparison
