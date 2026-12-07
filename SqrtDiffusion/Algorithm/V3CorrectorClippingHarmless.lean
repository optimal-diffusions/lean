import SqrtDiffusion.Algorithm.V3CorrectorClaimA
import SqrtDiffusion.Algorithm.V3CorrectorClipping
import SqrtDiffusion.Algorithm.V3CorrectorRetardedDrift
import SqrtDiffusion.Algorithm.Execution.CorrectorReferenceMarginal

/-!
# Claim A, "clipping is harmless" (retarded v3 corrector)

The exact drift of the clipped diffusion is `Π_R` applied to the exact remaining drift
`V = (1+η)[m_{s+τ}(x^q) - m̂^G_{s+τ}]` (`retardedRemainingDrift`); in the clock coordinate `σ` the normalized
drifts are `D_unc = e^{-ητ} V` and `D* = e^{-ητ} Π_R V` (`baselineDrift` for the exact score).  Their difference
has norm `e^{-ητ} (‖V‖ - R)_+`.

`lem:drift-comparison` for the unbounded exact drift (the manuscript's Lemma, proved there by stopping the
change of measure) is the one fact of Claim A that is not proved here; its instance reads
`KL(P*_clip ‖ P*) ≤ (1/4η) E_{P*_clip} ∫ |D_unc - D*|² dσ` (the clipping drift comparison (`corrector_two_tilt_kl`)).  This module proves
the estimate that follows: `E_{P*_clip} ∫ |D_unc - D*|² ≤ T √B R² 2^{-p}` with
`B = e^{R² clock(h)/(2η)}` from `E_G Z² ≤ B` (exponential martingale with doubled integrand) and the fixed time
`L^p` bounds `‖V(σ,·)‖_{L^p(G)} ≤ R/4` of `prop:remaining-drift`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory

universe u
variable {ι : Type u} [Fintype ι]

/-- The radial clipping removes exactly the excess norm: `‖v - clip_R v‖ = (‖v‖ - R)_+`. -/
theorem norm_sub_correctorClip_v3 {R : ℝ} (hR : 0 ≤ R) (v : EuclideanSpace ℝ ι) :
    ‖v - correctorClip R v‖ = max (‖v‖ - R) 0 := by
  by_cases hv : ‖v‖ ≤ R
  · rw [correctorClip_of_norm_le hv, sub_self, norm_zero, max_eq_right (by linarith)]
  · rw [not_le] at hv
    have hn : 0 < ‖v‖ := hR.trans_lt hv
    rw [correctorClip_of_norm_gt hv, max_eq_left (by linarith)]
    have e : v - (R / ‖v‖) • v = ((‖v‖ - R) / ‖v‖) • v := by
      match_scalars
      field_simp
    rw [e, norm_smul_of_nonneg (div_nonneg (by linarith) hn.le)]
    field_simp

end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open scoped ENNReal
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} {H : Type v} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The unclipped normalized drift `D_unc(σ) = e^{-ητ} V(σ, Y_σ)` along the baseline coordinate. -/
def unclippedBaselineDrift (t : Icc 0 (correctorClock eta h)) (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    EuclideanSpace ℝ ι :=
  Real.exp (-eta * correctorInverseClock eta t) •
    retardedRemainingDrift hJ s h eta prior (z ω.1) (m ω.1) (stored ω.1) t
      (correctorBrownianBaseline h eta t ω)

omit [MeasurableSpace H] in
/-- For the exact score the baseline drift is the clipped unclipped drift. -/
theorem baselineDrift_exact_eq (t : Icc 0 (correctorClock eta h))
    (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    baselineDrift hJ s h eta R z m stored (exactVarianceScore prior) t ω =
      Real.exp (-eta * correctorInverseClock eta t) •
        correctorClip R (retardedRemainingDrift hJ s h eta prior (z ω.1) (m ω.1) (stored ω.1) t
          (correctorBrownianBaseline h eta t ω)) := by
  unfold baselineDrift labelledDrift
  rw [run_driftProgram, ite_eq_left t.2, run_driftCore]
  simp only [Oracle.ScoreEvaluation.evaluate_eq, normalizedField_exactVarianceScore, driftReply,
    driftQuery, retardedRemainingDrift, correctorQueryTime]

omit [MeasurableSpace H] in
/-- Pointwise: `‖D_unc - D*‖ = e^{-ητ} (‖V‖ - R)_+`. -/
theorem norm_unclipped_sub_baseline (hR : 0 ≤ R) (t : Icc 0 (correctorClock eta h))
    (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    ‖unclippedBaselineDrift hJ s h eta z m stored prior t ω -
        baselineDrift hJ s h eta R z m stored (exactVarianceScore prior) t ω‖ =
      Real.exp (-eta * correctorInverseClock eta t) *
        max (‖retardedRemainingDrift hJ s h eta prior (z ω.1) (m ω.1) (stored ω.1) t
          (correctorBrownianBaseline h eta t ω)‖ - R) 0 := by
  rw [baselineDrift_exact_eq]
  unfold unclippedBaselineDrift
  rw [← smul_sub, norm_smul_of_nonneg (Real.exp_pos _).le, norm_sub_correctorClip_v3 hR]

/-- The unclipped normalized remaining drift along the baseline, as a field on `Icc × path space`. -/
def remainingDriftField (t : Icc 0 (correctorClock eta h)) (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    EuclideanSpace ℝ ι :=
  retardedRemainingDrift hJ s h eta prior (z ω.1) (m ω.1) (stored ω.1) t (correctorBrownianBaseline h eta t ω)

theorem measurable_remainingDriftField (heta : 0 < eta) (hh : 0 ≤ h) (hz : Measurable z)
    (hm : Measurable m) (hp : Measurable stored) :
    Measurable (fun p : Icc 0 (correctorClock eta h) × (H × VectorPath 0 (correctorClock eta h) ι) =>
      remainingDriftField hJ s h eta z m stored prior p.1 p.2) := by
  have hY : IsProgressive (brownianHistoryFiltration (correctorClock_nonneg heta hh))
      (correctorBrownianBaseline (H := H) (ι := ι) h eta) :=
    fun t => (isProgressive_brownianValue (correctorClock_nonneg heta hh) t).const_smul (Real.sqrt (2 * eta))
  have hYm := measurable_process _ (correctorClock_nonneg heta hh) _ hY
  have hσ : Measurable (fun p : Icc 0 (correctorClock eta h) × (H × VectorPath 0 (correctorClock eta h) ι) =>
      (p.1 : ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hz' : Measurable (fun p : Icc 0 (correctorClock eta h) × (H × VectorPath 0 (correctorClock eta h) ι) =>
      z p.2.1) := hz.comp (measurable_fst.comp measurable_snd)
  have hm' : Measurable (fun p : Icc 0 (correctorClock eta h) × (H × VectorPath 0 (correctorClock eta h) ι) =>
      m p.2.1) := hm.comp (measurable_fst.comp measurable_snd)
  have hp' : Measurable (fun p : Icc 0 (correctorClock eta h) × (H × VectorPath 0 (correctorClock eta h) ι) =>
      stored p.2.1) := hp.comp (measurable_fst.comp measurable_snd)
  have hq := measurable_queryPoint hJ s h eta hz' hm' hYm hp' hσ
  have hpm : Measurable (fun q : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior q.1 q.2) := by
    have := Oracle.measurable_normalizedField (measurable_exactVarianceScore prior)
    rwa [normalizedField_exactVarianceScore] at this
  have hqt : Measurable (fun p : Icc 0 (correctorClock eta h) × (H × VectorPath 0 (correctorClock eta h) ι) =>
      correctorQueryTime s eta (p.1 : ℝ)) := by
    unfold correctorQueryTime
    exact measurable_const.add ((measurable_correctorInverseClock eta).comp hσ)
  have hrm := measurable_correctorGuidingMean hJ s h eta hz' hm' hp' hqt
  exact (((hpm.comp (hqt.prodMk hq)).sub hrm).const_smul (1 + eta))

/-- The unclipped remaining drift, zero-extended in the clock time. -/
def remainingDriftZero (σ : ℝ) (ω : H × VectorPath 0 (correctorClock eta h) ι) : EuclideanSpace ℝ ι :=
  intervalZero (remainingDriftField hJ s h eta z m stored prior) σ ω

/-- The energy `∫ |D_unc - D*|² dσ` of the clipped part of the exact drift (extended-valued). -/
def clippingEnergy (ω : H × VectorPath 0 (correctorClock eta h) ι) : ℝ≥0∞ :=
  ∫⁻ σ in Icc 0 (correctorClock eta h), ENNReal.ofReal
    (‖intervalZero (unclippedBaselineDrift hJ s h eta z m stored prior) σ ω -
      intervalZero (baselineDrift hJ s h eta R z m stored (exactVarianceScore prior)) σ ω‖ ^ 2)

variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (μ : Measure H) [IsProbabilityMeasure μ]

/-- **Clipping is harmless: the energy estimate.**  Under the exact clipped tilt `Q*`,
`E_{Q*}[∫_0^{clock(h)} |D_unc - D*|² dσ] ≤ clock(h) √B R² 2^{-q}` with `B = exp((R/√(2η))² clock(h))`,
provided the unclipped remaining drift satisfies the fixed time moment bounds
`E_G ‖V(σ, Y_σ)‖^q ≤ (R/4)^q` for `σ ∈ (0, clock(h)]` (these are `prop:remaining-drift`, applied per label
and transferred to the Gaussian reference law by `correctorBrownianBaseline_integral_le`). -/
theorem clipping_energy_lintegral_le {q : ℝ} (hRpos : 0 < R) (hq : 4 ≤ q)
    (hmom : ∀ σ ∈ Ioc 0 (correctorClock eta h),
      ∫⁻ ω, ENNReal.ofReal (‖remainingDriftZero hJ s h eta z m stored prior σ ω‖ ^ q)
        ∂(μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι)) ≤ ENNReal.ofReal ((R / 4) ^ q)) :
    ∫⁻ ω, clippingEnergy hJ s h eta R z m stored prior ω
      ∂(auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le hz hm hp
        (measurable_exactVarianceScore prior) μ) ≤
    ENNReal.ofReal (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
      correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))) := by
  set G := μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι) with hG
  have hK : 0 ≤ R / Real.sqrt (2 * eta) := div_nonneg hRpos.le (Real.sqrt_nonneg _)
  set Zf := brownianEndpointExponential (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R z m stored (exactVarianceScore prior))
    (isProgressive_brownianCoefficient hJ s h eta R z m stored (exactVarianceScore prior) heta hh hz hm hp
      (measurable_exactVarianceScore prior)) hK
    (norm_brownianCoefficient_le hJ s h eta R z m stored (exactVarianceScore prior) heta hRpos.le) 1 with hZf
  have hQ : auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le hz hm hp
      (measurable_exactVarianceScore prior) μ = G.withDensity (fun ω => ENNReal.ofReal (Zf ω)) := rfl
  have hn := brownianEndpointExponential_normalization (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R z m stored (exactVarianceScore prior))
    (isProgressive_brownianCoefficient hJ s h eta R z m stored (exactVarianceScore prior) heta hh hz hm hp
      (measurable_exactVarianceScore prior)) hK
    (norm_brownianCoefficient_le hJ s h eta R z m stored (exactVarianceScore prior) heta hRpos.le) 1
  have hZpos : ∀ ω, 0 ≤ Zf ω := fun ω => (Real.exp_pos _).le
  set Zm := hn.1.aestronglyMeasurable.mk Zf with hZm
  have hZmeas : Measurable Zm := hn.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : Zf =ᵐ[G] Zm := hn.1.aestronglyMeasurable.ae_eq_mk
  set Z₀ : H × VectorPath 0 (correctorClock eta h) ι → ℝ := fun ω => max (Zm ω) 0 with hZ₀
  have hZ₀m : Measurable Z₀ := hZmeas.max measurable_const
  have hZ₀0 : ∀ ω, 0 ≤ Z₀ ω := fun ω => le_max_right _ _
  have hae₀ : Zf =ᵐ[G] Z₀ := by
    filter_upwards [hae] with ω hω
    simp only [hZ₀]
    rw [← hω, max_eq_left (hZpos ω)]
  have hQ₀ : auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le hz hm hp
      (measurable_exactVarianceScore prior) μ = G.withDensity (fun ω => ENNReal.ofReal (Z₀ ω)) := by
    rw [hQ]
    exact withDensity_congr_ae (hae₀.mono fun ω hω => congrArg ENNReal.ofReal hω)
  -- the second moment of the density
  have hZ2 : ∫⁻ ω, ENNReal.ofReal (Z₀ ω ^ 2) ∂G ≤ ENNReal.ofReal (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
      correctorClock eta h)) := by
    have := brownianEndpointExponential_sq_lintegral_le (correctorClock_nonneg heta hh) μ
      (brownianCoefficient hJ s h eta R z m stored (exactVarianceScore prior))
      (isProgressive_brownianCoefficient hJ s h eta R z m stored (exactVarianceScore prior) heta hh hz hm hp
        (measurable_exactVarianceScore prior)) hK
      (norm_brownianCoefficient_le hJ s h eta R z m stored (exactVarianceScore prior) heta hRpos.le)
    rw [sub_zero] at this
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) this
    filter_upwards [hae₀] with ω hω
    rw [← hω]
  -- joint measurability of the norms of the unclipped drift
  have hVm := measurable_remainingDriftField hJ s h eta z m stored prior heta hh hz hm hp
  have hVz : Measurable (fun q : ℝ × (H × VectorPath 0 (correctorClock eta h) ι) =>
      remainingDriftZero hJ s h eta z m stored prior q.1 q.2) :=
    measurable_intervalZero _ hVm
  set X : ℝ × (H × VectorPath 0 (correctorClock eta h) ι) → ℝ := fun q =>
    ‖remainingDriftZero hJ s h eta z m stored prior q.1 q.2‖ with hX
  have hXm : Measurable X := hVz.norm
  set w : ℝ → ℝ := fun σ => Real.exp (-eta * correctorInverseClock eta σ) with hw
  have hwm : Measurable w := by
    rw [hw]
    exact ((measurable_correctorInverseClock eta).const_mul (-eta)).exp
  have hw01 : ∀ σ ∈ Ioc 0 (correctorClock eta h), 0 ≤ w σ ∧ w σ ≤ 1 := by
    intro σ hσ
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have := correctorInverseClock_nonneg heta hσ.1.le
    nlinarith
  -- the clipping energy as the abstract energy
  have hpt : ∀ ω, clippingEnergy hJ s h eta R z m stored prior ω =
      ∫⁻ σ in Icc 0 (correctorClock eta h),
        ENNReal.ofReal ((w σ * max (X (σ, ω) - R) 0) ^ 2) := by
    intro ω
    unfold clippingEnergy
    refine setLIntegral_congr_fun measurableSet_Icc (fun σ hσ => ?_)
    congr 1
    have hmem : σ ∈ Icc 0 (correctorClock eta h) := hσ
    have := norm_unclipped_sub_baseline hJ s h eta R z m stored prior hRpos.le ⟨σ, hmem⟩ ω
    have e1 : intervalZero (unclippedBaselineDrift hJ s h eta z m stored prior) σ ω =
        unclippedBaselineDrift hJ s h eta z m stored prior ⟨σ, hmem⟩ ω := intervalZero_of_mem _ ⟨σ, hmem⟩ ω
    have e2 : intervalZero (baselineDrift hJ s h eta R z m stored (exactVarianceScore prior)) σ ω =
        baselineDrift hJ s h eta R z m stored (exactVarianceScore prior) ⟨σ, hmem⟩ ω :=
      intervalZero_of_mem _ ⟨σ, hmem⟩ ω
    have e3 : remainingDriftZero hJ s h eta z m stored prior σ ω =
        remainingDriftField hJ s h eta z m stored prior ⟨σ, hmem⟩ ω := intervalZero_of_mem _ ⟨σ, hmem⟩ ω
    rw [e1, e2, this]
    simp only [hX, hw, e3, remainingDriftField]
  have hEm : Measurable (fun ω => ∫⁻ σ in Icc 0 (correctorClock eta h),
      ENNReal.ofReal ((w σ * max (X (σ, ω) - R) 0) ^ 2)) := by
    have hf : Measurable (fun q : ℝ × (H × VectorPath 0 (correctorClock eta h) ι) =>
        ENNReal.ofReal ((w q.1 * max (X q - R) 0) ^ 2)) :=
      (((hwm.comp measurable_fst).mul ((hXm.sub_const R).max measurable_const)).pow_const 2).ennreal_ofReal
    exact hf.lintegral_prod_left' (μ := volume.restrict (Icc 0 (correctorClock eta h)))
  have hB : 0 < Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 * correctorClock eta h) := Real.exp_pos _
  have habs := SqrtDiffusion.Algorithm.V3Clipping.clipping_energy_bound G Z₀ hZ₀m hZ₀0 hB hZ2 X hXm
    (fun _ => norm_nonneg _) w hwm hw01 hRpos hq (by simpa [hX] using hmom)
  calc ∫⁻ ω, clippingEnergy hJ s h eta R z m stored prior ω ∂(auxiliaryTilt hJ s h eta R z m stored
        (exactVarianceScore prior) heta hh hRpos.le hz hm hp (measurable_exactVarianceScore prior) μ)
      = ∫⁻ ω, ENNReal.ofReal (Z₀ ω) * (∫⁻ σ in Icc 0 (correctorClock eta h),
          ENNReal.ofReal ((w σ * max (X (σ, ω) - R) 0) ^ 2)) ∂G := by
        rw [hQ₀, lintegral_withDensity_eq_lintegral_mul _ hZ₀m.ennreal_ofReal]
        · simp only [Pi.mul_apply, hpt]
        · simpa only [← hpt] using hEm
    _ ≤ _ := habs

/-- The unclipped remaining drift at a label and a point, as a jointly measurable function. -/
theorem measurable_retardedRemainingDrift_label (σ : ℝ) (hz : Measurable z) (hm : Measurable m)
    (hp : Measurable stored) :
    Measurable (fun q : H × EuclideanSpace ℝ ι =>
      retardedRemainingDrift hJ s h eta prior (z q.1) (m q.1) (stored q.1) σ q.2) := by
  have hz' : Measurable (fun q : H × EuclideanSpace ℝ ι => z q.1) := hz.comp measurable_fst
  have hm' : Measurable (fun q : H × EuclideanSpace ℝ ι => m q.1) := hm.comp measurable_fst
  have hp' : Measurable (fun q : H × EuclideanSpace ℝ ι => stored q.1) := hp.comp measurable_fst
  have hq := measurable_queryPoint hJ s h eta hz' hm' measurable_snd hp'
    (measurable_const (a := σ))
  have hpm : Measurable (fun q : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior q.1 q.2) := by
    have := Oracle.measurable_normalizedField (measurable_exactVarianceScore prior)
    rwa [normalizedField_exactVarianceScore] at this
  have hrm := measurable_correctorGuidingMean hJ s h eta hz' hm' hp'
    (measurable_const (a := correctorQueryTime s eta σ))
  exact (((hpm.comp ((measurable_const (a := correctorQueryTime s eta σ)).prodMk hq)).sub hrm).const_smul
    (1 + eta))

/-- **Fixed-time moments of the unclipped drift under the Gaussian reference law.**  If for almost every label
`‖V(clock τ, √a g)‖_{L^r(γ_d)} ≤ R_b` for `τ ∈ (0,h]` (`a = e^{2ητ}-1`, the `L^p` bound of
`prop:remaining-drift`), then `E_G ‖V(σ, Y_σ)‖^r ≤ R_b^r` for every `σ ∈ (0, clock(h)]`. -/
theorem remainingDriftZero_moment_le (heta : 0 < eta) (hh : 0 ≤ h) (hz : Measurable z)
    (hm : Measurable m) (hp : Measurable stored) (μ : Measure H) [IsProbabilityMeasure μ]
    {r Rb : ℝ} (hr : 0 < r) (hRb : 0 ≤ Rb)
    (hLp : ∀ᵐ ℓ ∂μ, ∀ τ ∈ Ioc 0 h,
      eLpNorm (fun g => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ)
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
        (ENNReal.ofReal r) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal Rb) :
    ∀ σ ∈ Ioc 0 (correctorClock eta h),
      ∫⁻ ω, ENNReal.ofReal (‖remainingDriftZero hJ s h eta z m stored prior σ ω‖ ^ r)
        ∂(μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι)) ≤ ENNReal.ofReal (Rb ^ r) := by
  intro σ hσ
  have hσmem : σ ∈ Icc 0 (correctorClock eta h) := ⟨hσ.1.le, hσ.2⟩
  set t : Icc 0 (correctorClock eta h) := ⟨σ, hσmem⟩ with ht
  set τ := correctorInverseClock eta σ with hτdef
  have hτmem : τ ∈ Icc 0 h := (correctorInverseClock_mem_iff heta hσ.1.le).mp hσmem
  have hclock : correctorClock eta τ = σ := correctorClock_inverseClock heta hσ.1.le
  have hτpos : 0 < τ := by
    rcases hτmem.1.eq_or_lt with h0 | h0
    · exfalso
      have : correctorClock eta τ = 0 := by rw [← h0]; exact correctorClock_zero eta
      rw [hclock] at this
      linarith [hσ.1]
    · exact h0
  have hτ : τ ∈ Ioc 0 h := ⟨hτpos, hτmem.2⟩
  have hprec : correctorReferencePrecision eta τ = 2 * eta * σ := by
    rw [← hclock]; unfold correctorClock correctorReferencePrecision; field_simp
  set Phi : H × EuclideanSpace ℝ ι → ℝ≥0∞ := fun x => ENNReal.ofReal
    (‖retardedRemainingDrift hJ s h eta prior (z x.1) (m x.1) (stored x.1) σ x.2‖ ^ r) with hPhi
  have hPhim : Measurable Phi :=
    ((measurable_retardedRemainingDrift_label hJ s h eta z m stored prior σ hz hm hp).norm.pow_const
      r).ennreal_ofReal
  have hYm : Measurable (fun w : H × VectorPath 0 (correctorClock eta h) ι =>
      (w.1, correctorBrownianBaseline h eta t w)) :=
    measurable_fst.prodMk (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul
      (Real.sqrt (2 * eta)))
  have hpt : ∀ ω : H × VectorPath 0 (correctorClock eta h) ι,
      ENNReal.ofReal (‖remainingDriftZero hJ s h eta z m stored prior σ ω‖ ^ r) =
        Phi (ω.1, correctorBrownianBaseline h eta t ω) := by
    intro ω
    have e3 : remainingDriftZero hJ s h eta z m stored prior σ ω =
        remainingDriftField hJ s h eta z m stored prior t ω := intervalZero_of_mem _ t ω
    rw [e3]
    rfl
  have hFt : Measurable (fun q : H × EuclideanSpace ℝ ι => (q.1, Real.sqrt (2 * eta * t.val) • q.2)) :=
    measurable_fst.prodMk (measurable_snd.const_smul (Real.sqrt (2 * eta * t.val)))
  simp_rw [hpt]
  rw [← lintegral_map hPhim hYm, correctorBrownianBaseline_joint_law h eta heta hh μ t,
    lintegral_map hPhim hFt]
  have hm2 : Measurable (fun a : H × EuclideanSpace ℝ ι =>
      Phi (a.1, Real.sqrt (2 * eta * t.val) • a.2)) := hPhim.comp hFt
  rw [lintegral_prod _ hm2.aemeasurable]
  have hlab : ∀ᵐ ℓ ∂μ, ∫⁻ g, Phi (ℓ, Real.sqrt (2 * eta * t.val) • g) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ENNReal.ofReal (Rb ^ r) := by
    filter_upwards [hLp] with ℓ hℓ
    have hb := hℓ τ hτ
    have e1 : (fun g : EuclideanSpace ℝ ι => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ)
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g)) =
        fun g => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ) σ
          (Real.sqrt (2 * eta * t.val) • g) := by
      funext g; rw [hclock, hprec]
    rw [e1] at hb
    have hrpow : ∫⁻ g, Phi (ℓ, Real.sqrt (2 * eta * t.val) • g) ∂stdGaussian (EuclideanSpace ℝ ι) =
        eLpNorm' (fun g => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ) σ
          (Real.sqrt (2 * eta * t.val) • g)) r (stdGaussian (EuclideanSpace ℝ ι)) ^ r := by
      rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' hr]
      refine lintegral_congr fun g => ?_
      simp only [hPhi, ← ofReal_norm]
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    rw [hrpow]
    have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    have hmeasℓ : AEStronglyMeasurable (fun g : EuclideanSpace ℝ ι =>
        retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ) σ
          (Real.sqrt (2 * eta * t.val) • g)) (stdGaussian (EuclideanSpace ℝ ι)) :=
      ((measurable_retardedRemainingDrift_label hJ s h eta z m stored prior σ hz hm hp).comp
        (measurable_const.prodMk (measurable_id.const_smul (Real.sqrt (2 * eta * t.val))))).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' hne ENNReal.ofReal_ne_top hmeasℓ, ENNReal.toReal_ofReal hr.le] at hb
    calc eLpNorm' _ r (stdGaussian (EuclideanSpace ℝ ι)) ^ r ≤ (ENNReal.ofReal Rb) ^ r :=
          ENNReal.rpow_le_rpow hb hr.le
      _ = ENNReal.ofReal (Rb ^ r) := ENNReal.ofReal_rpow_of_nonneg hRb hr.le
  calc ∫⁻ ℓ, ∫⁻ g, Phi (ℓ, Real.sqrt (2 * eta * t.val) • g) ∂stdGaussian (EuclideanSpace ℝ ι) ∂μ
      ≤ ∫⁻ ℓ, ENNReal.ofReal (Rb ^ r) ∂μ := lintegral_mono_ae hlab
    _ = ENNReal.ofReal (Rb ^ r) := by simp

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
