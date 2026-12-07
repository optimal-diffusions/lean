import SqrtDiffusion.Predictor.NovemberRetainedStart
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Joint Borel measurability for the finite Picard recursion, with the
actual posterior kernel and no almost-everywhere choices. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {X : Type*} [MeasurableSpace X]

private theorem measurable_posteriorIntegral {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (s : ℝ) {z : X → E} (hz : Measurable z) {f : X × E → G} (hf : Measurable f) :
    Measurable (fun w => ∫ x, f (w,x) ∂Channel.posterior prior s (z w)) := by
  let κ := (Channel.posterior prior s).comap z hz
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private theorem measurable_mean_at (s : ℝ) {z : X → E} (hz : Measurable z) :
    Measurable (fun w => Channel.posteriorMean prior s (z w)) :=
  (measurable_posteriorMean prior).comp (measurable_const.prodMk hz)

private theorem measurable_fluctuation_at (s : ℝ) {z x : X → E}
    (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun w => Channel.posteriorFluctuation prior s (z w) (x w)) := by
  unfold Channel.posteriorFluctuation
  exact ((measurable_const (a := Real.exp s)).smul hx).sub (measurable_mean_at prior s hz)

private theorem measurable_exponent_at (s : ℝ) {z x : X → E} {v : X → EulerTiltParameter ι}
    (hz : Measurable z) (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun w => channelComplexTiltExponent prior s (z w) (v w) (x w)) := by
  have hm := measurable_mean_at prior s hz
  have hu := measurable_fluctuation_at prior s hz hx
  have hv₁ := measurable_fst.comp hv
  have hv₂ := measurable_snd.comp hv
  unfold channelComplexTiltExponent eulerTiltExponent complexBilinearRealDot
  fun_prop

private theorem measurable_covTrace_at (s : ℝ) {z : X → E} (hz : Measurable z) :
    Measurable (fun w => Matrix.trace (channelCovarianceMatrix prior s (z w))) := by
  simp only [Matrix.trace, Matrix.diag, channelCovarianceMatrix_eq_secondMomentMatrix]
  apply Finset.measurable_sum
  intro i _
  unfold secondMomentMatrix
  refine measurable_posteriorIntegral prior s hz (f := fun w : X × E =>
    Channel.posteriorFluctuation prior s (z w.1) w.2 i *
      Channel.posteriorFluctuation prior s (z w.1) w.2 i) ?_
  have hu := measurable_fluctuation_at prior s (hz.comp measurable_fst)
    (measurable_snd : Measurable (Prod.snd : X × E → E))
  fun_prop

theorem measurable_centeredPotential_at (s p : ℝ) {z : X → E} {v : X → EulerTiltParameter ι}
    (hz : Measurable z) (hv : Measurable v) :
    Measurable (fun w => centeredPotential prior s (z w) (v w) p) := by
  unfold centeredPotential logExpMoment
  apply Real.measurable_log.comp
  refine measurable_posteriorIntegral prior s hz (f := fun w : X × E =>
    Real.exp (centeredPotentialIntegrand prior s (z w.1) (v w.1) p w.2)) ?_
  have hb := measurable_exponent_at prior s (hz.comp measurable_fst) measurable_snd
    (hv.comp measurable_fst)
  have hc := (measurable_covTrace_at prior s hz).comp
    (measurable_fst : Measurable (Prod.fst : X × E → X))
  have hv₁ := (measurable_fst.comp hv).comp
    (measurable_fst : Measurable (Prod.fst : X × E → X))
  have hL : Measurable (fun w : X × E => centeredLikelihood prior s (z w.1) (v w.1) w.2) := by
    unfold centeredLikelihood
    fun_prop
  have hr := Complex.continuous_re.measurable.comp hL
  have hi := Complex.continuous_im.measurable.comp hL
  unfold centeredPotentialIntegrand
  have he := Real.continuous_exp.measurable.comp ((hr.add hi.norm).const_mul p)
  change Measurable (fun w : X × E => Real.exp (p *
    ((centeredLikelihood prior s (z w.1) (v w.1) w.2).re +
      ‖(centeredLikelihood prior s (z w.1) (v w.1) w.2).im‖))) at he
  simpa only [Real.norm_eq_abs] using he

private theorem measurable_density_at (s : ℝ) {z x : X → E}
    {v : X → EulerTiltParameter ι} (hz : Measurable z) (hx : Measurable x)
    (hv : Measurable v) :
    Measurable (fun w => channelComplexTiltDensity prior s (z w) (v w) (x w)) := by
  unfold channelComplexTiltDensity normalizedDensity partition
  apply Measurable.div
  · exact Complex.continuous_exp.measurable.comp (measurable_exponent_at prior s hz hx hv)
  · refine measurable_posteriorIntegral prior s hz (f := fun w : X × E =>
      Complex.exp (channelComplexTiltExponent prior s (z w.1) (v w.1) w.2)) ?_
    exact Complex.continuous_exp.measurable.comp
      (measurable_exponent_at prior s (hz.comp measurable_fst) measurable_snd
        (hv.comp measurable_fst))

theorem measurable_centeredVelocity_at (s : ℝ) {z : X → E} {v : X → EulerTiltParameter ι}
    (hz : Measurable z) (hv : Measurable v) :
    Measurable (fun w => centeredVelocity prior s (z w) (v w)) := by
  unfold centeredVelocity
  apply Measurable.smul (Complex.continuous_exp.measurable.comp (measurable_fst.comp hv))
  apply (WithLp.measurable_toLp 2 (Π _ : ι, ℂ)).comp
  apply Measurable.of_eval
  intro i
  unfold complexWeightedMean
  refine measurable_posteriorIntegral prior s hz (f := fun w : X × E =>
    channelComplexTiltDensity prior s (z w.1) (v w.1) w.2 *
      (Channel.posteriorFluctuation prior s (z w.1) w.2 i : ℂ)) ?_
  have hd := measurable_density_at prior s (hz.comp measurable_fst) measurable_snd
    (hv.comp measurable_fst)
  have hu := measurable_fluctuation_at prior s (hz.comp measurable_fst)
    (measurable_snd : Measurable (Prod.snd : X × E → E))
  fun_prop

theorem measurable_centeredPicardIterate (s : ℝ) (n : ℕ) :
    Measurable (fun w : E × ℂ => centeredPicardIterate prior s w.1 n w.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [centeredPicardIterate, centeredPicardStep]
    apply measurable_snd.smul
    rw [show (fun w : E × ℂ =>
      ∫ r in (0:ℝ)..1, centeredPicardIntegrand prior s w.1
        (centeredPicardIterate prior s w.1 n) w.2 r) = fun w =>
      ∫ r in Ioc (0:ℝ) 1, centeredPicardIntegrand prior s w.1
        (centeredPicardIterate prior s w.1 n) w.2 r by
      funext w
      exact intervalIntegral.integral_of_le zero_le_one]
    let u (q : (E × ℂ) × ℝ) : ℂ := (q.2:ℂ)*q.1.2
    have hu : Measurable u := by unfold u; fun_prop
    have hz : Measurable (fun q : (E × ℂ) × ℝ => q.1.1) :=
      measurable_fst.comp measurable_fst
    have h := measurable_centeredVelocity_at prior s hz
      (hu.prodMk (ih.comp (hz.prodMk hu)))
    exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_picardStartScore (s p : ℝ) (n : ℕ) (t : ℂ) :
    Measurable (picardStartScore prior s p n t) :=
  measurable_centeredPotential_at prior s p measurable_id
    (measurable_const.prodMk ((measurable_centeredPicardIterate prior s n).comp
      (measurable_id.prodMk measurable_const)))


private theorem closed_sublevel_of_dense_test {D : Set ℂ} {u : ℕ → D}
    (hu : DenseRange u) {f : ℂ → ℝ} (hF : ContinuousOn f D) {c : ℝ}
    (hm : ∀ j, f ((u j : D) : ℂ) ≤ c) (t : ℂ) (ht : t ∈ D) : f t ≤ c := by
  let S : Set D := {w | f (w : ℂ) ≤ c}
  have hf : Continuous (fun w : D => f (w : ℂ)) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  have hs : IsClosed S := isClosed_le hf continuous_const
  have hin : range u ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact hm j
  exact closure_minimal hin hs (hu ⟨t,ht⟩)

private theorem measurableSet_retainedStart_of_continuousOn
    (initial : Set X) (D : Set ℂ) (score : ℕ → ℂ → X → ℝ) (cut : ℝ) (N : ℕ)
    (hi : MeasurableSet initial) (hD : D.Nonempty)
    (hm : ∀ k < N, ∀ t ∈ D, Measurable (score k t))
    (hc : ∀ k < N, ∀ x ∈ retainedStart initial D score cut k,
      ContinuousOn (fun t => score k t x) D) :
    MeasurableSet (retainedStart initial D score cut N) := by
  let : Nonempty D := hD.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq D
  exact measurableSet_retainedStart initial D score cut (fun j => (u j : ℂ)) N
    hi (fun j => (u j).2) (fun k hk j => hm k hk _ (u j).2)
    (fun k hk x hx hs t ht => closed_sublevel_of_dense_test hu (hc k hk x hx) hs t ht)

/-- Borel measurability for the actual retained start event. Continuity is
only required on the pre-test set, where the path modulus applies. -/
theorem measurableSet_picardRetainedStart (initial : Set E)
    (s H γ τ₀ p ℓ : ℝ) (N : ℕ)
    (hi : MeasurableSet initial)
    (hD : (centeredPicardTimeDomain H γ τ₀).Nonempty)
    (hc : ∀ k < N, ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k,
      ContinuousOn (fun t => picardStartScore prior s p k t z)
        (centeredPicardTimeDomain H γ τ₀)) :
    MeasurableSet (picardRetainedStart prior initial s H γ τ₀ p ℓ N) := by
  unfold picardRetainedStart at hc ⊢
  exact measurableSet_retainedStart_of_continuousOn initial
    (centeredPicardTimeDomain H γ τ₀) (picardStartScore prior s p) (ℓ-2) N hi hD
    (fun k _ t _ => measurable_picardStartScore prior s p k t) hc

/-- The actual finite-exclusion theorem with score measurability discharged. -/
theorem measure_picardRetainedStart_exception_le_of_transport
    (μ : Measure E) (initial : Set E) (s H γ τ₀ p ℓ : ℝ)
    (N : ℕ) {m : ℕ} (net : Fin m → ℂ) (C : ENNReal)
    (hnet : ∀ k < N, ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k,
      ∀ t ∈ centeredPicardTimeDomain H γ τ₀,
        ∃ j, picardStartScore prior s p k t z ≤ picardStartScore prior s p k (net j) z + 1)
    (htransport : ∀ k < N, ∀ j,
      (∫⁻ z in picardRetainedStart prior initial s H γ τ₀ p ℓ k,
        ENNReal.ofReal (Real.exp (picardStartScore prior s p k (net j) z)) ∂μ) ≤ C) :
    μ (initial \ picardRetainedStart prior initial s H γ τ₀ p ℓ N) ≤
      (N : ENNReal) * (m : ENNReal) * (C / ENNReal.ofReal (Real.exp (ℓ-3))) :=
  measure_picardRetainedStart_exception_le prior μ initial s H γ τ₀ p ℓ N net C
    (fun k _ j => measurable_picardStartScore prior s p k (net j)) hnet htransport


open scoped ENNReal

/-- The score at time zero is exactly zero for every finite Picard round. -/
theorem picardStartScore_zero (s p : ℝ) (n : ℕ) (z : E) :
    picardStartScore prior s p n 0 z = 0 := by
  simp only [picardStartScore, centeredPicardIterate_zero, centeredPotential_zero]

/-- Small-time branch of the fixed-time moment argument: the uniform
time modulus controls the score relative to its zero value. -/
theorem lintegral_picardStartScore_le_of_small_time
    (μ : Measure E) (initial : Set E) (s H γ τ₀ p ℓ M b : ℝ) (n : ℕ) (t : ℂ)
    (hμ : μ univ ≤ 1) (ht : M * ‖t‖ ≤ b)
    (hmod : ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ n,
      |picardStartScore prior s p n t z - picardStartScore prior s p n 0 z| ≤ M * ‖t‖) :
    (∫⁻ z in picardRetainedStart prior initial s H γ τ₀ p ℓ n,
      ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z)) ∂μ) ≤
      ENNReal.ofReal (Real.exp b) := by
  let R := picardRetainedStart prior initial s H γ τ₀ p ℓ n
  have hbound : ∀ z ∈ R, ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z)) ≤
      ENNReal.ofReal (Real.exp b) := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := hmod z hz
    rw [picardStartScore_zero, sub_zero] at h
    exact (le_abs_self _).trans (h.trans ht)
  calc
    _ ≤ ∫⁻ _ in R, ENNReal.ofReal (Real.exp b) ∂μ :=
      setLIntegral_mono measurable_const hbound
    _ = ENNReal.ofReal (Real.exp b) * μ R := by simp
    _ ≤ ENNReal.ofReal (Real.exp b) * 1 := by
      gcongr
      exact (measure_mono (subset_univ R)).trans hμ
    _ = _ := mul_one _


/-- Instantiate the error margin using a geometric net and the Lipschitz
bound on the score of the next test. -/
theorem picardStartScore_net_margin
    (initial : Set E) (s H γ τ₀ p ℓ M ε : ℝ) (k : ℕ)
    {m : ℕ} (net : Fin m → ℂ) (hε : M*ε ≤ 1) (hM : 0 ≤ M)
    {z : E} (hz : z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k)
    (hnet : ∀ t ∈ centeredPicardTimeDomain H γ τ₀,
      ∃ j, net j ∈ centeredPicardTimeDomain H γ τ₀ ∧ ‖t-net j‖ ≤ ε)
    (hmod : ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k,
      ∀ t ∈ centeredPicardTimeDomain H γ τ₀, ∀ u ∈ centeredPicardTimeDomain H γ τ₀,
        |picardStartScore prior s p k t z - picardStartScore prior s p k u z| ≤ M*‖t-u‖)
    (t : ℂ) (ht : t ∈ centeredPicardTimeDomain H γ τ₀) :
    ∃ j, picardStartScore prior s p k t z ≤ picardStartScore prior s p k (net j) z + 1 := by
  obtain ⟨j, hj, hdist⟩ := hnet t ht
  have hb := (hmod z hz t ht (net j) hj).trans
    ((mul_le_mul_of_nonneg_left hdist hM).trans hε)
  exact ⟨j, sub_le_iff_le_add'.mp ((le_abs_self _).trans hb)⟩


theorem measurable_channelCovarianceTrace (s : ℝ) :
    Measurable (fun z => Matrix.trace (channelCovarianceMatrix prior s z)) :=
  measurable_covTrace_at prior s measurable_id

end SqrtDiffusion.Predictor.NovemberCausal
