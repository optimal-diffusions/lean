import SqrtDiffusion.Diffusion.FilteredEndpointTiltedMeasure
import Mathlib.Tactic.FieldSimp

/-! A one-sided bounded-loss estimate for the actual bounded displacement
tilt. The deterministic energy cap eliminates a stopping argument in this
comparison only: the comparison with the *unclipped* exact drift is separate. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

def exponentialDensity {Ω : Type*} (I A : Ω → ℝ) (k : ℝ) (w : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (k*I w-k^2/2*A w))

/-- Optimize the exponential Markov bound directly on the original space.
Only the auxiliary stochastic exponential at the single optimizing tilt is
normalized. No RN logarithm on canonical path space is needed here. -/
theorem boundedLoss_of_deterministic_energy {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (I A : Ω → ℝ) (hI : Measurable I) (hA : Measurable A)
    (u : ℝ) (hu : 0 < u) (hu2 : u < 2)
    (hcap : ∀ᵐ w ∂Q, A w ≤ u)
    (hone : (∫⁻ w, exponentialDensity I A ((1-u/2)/u+1) w ∂Q) = 1)
    (ψ : Ω → ℝ≥0∞) (hψ : Measurable ψ) (hψ1 : ∀ w, ψ w ≤ 1) :
    (∫⁻ w, ψ w ∂Q.withDensity (exponentialDensity I A 1)) ≤
      ENNReal.ofReal (Real.exp 1)*(∫⁻ w, ψ w ∂Q) +
        ENNReal.ofReal (Real.exp (-(1-u/2)^2/(2*u))) := by
  let q := (1-u/2)/u
  let k := q+1
  let e := ENNReal.ofReal (Real.exp 1)
  let ρ := ENNReal.ofReal (Real.exp (-(1-u/2)^2/(2*u)))
  let L := exponentialDensity I A 1
  let Lk := exponentialDensity I A k
  have hL : Measurable L := by unfold L exponentialDensity; fun_prop
  have hLk : Measurable Lk := by unfold Lk exponentialDensity; fun_prop
  have hq : 0 < q := div_pos (by linarith) hu
  have hk : 0 ≤ k := by dsimp [k]; linarith
  rw [lintegral_withDensity_eq_lintegral_mul _ hL hψ]
  have hpoint : ∀ᵐ w ∂Q, L w*ψ w ≤ e*ψ w + ρ*Lk w := by
    filter_upwards [hcap] with w hw
    by_cases h : L w ≤ e
    · exact ((by gcongr : L w*ψ w ≤ e*ψ w)).trans le_self_add
    · have hlog : 1 < I w-A w/2 := by
        apply Real.exp_lt_exp.mp
        have hv : ENNReal.ofReal (Real.exp 1) <
            ENNReal.ofReal (Real.exp (I w-A w/2)) := by
          simpa [L,e,exponentialDensity, div_eq_mul_inv, mul_comm] using lt_of_not_ge h
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hv
      have heq : -q+q*k*u/2 = -(1-u/2)^2/(2*u) := by
        dsimp [q,k]
        field_simp [hu.ne']
        ring
      have hlogLe : (I w-A w/2) - (k*I w-k^2/2*A w) ≤ -q+q*k*u/2 := by
        have hA' := mul_le_mul_of_nonneg_left hw (show 0 ≤ q*k/2 by positivity)
        have hI' := mul_le_mul_of_nonneg_left hlog.le hq.le
        dsimp [k] at *
        nlinarith only [hA', hI']
      have hLw : L w ≤ ρ*Lk w := by
        dsimp [L,ρ,Lk,exponentialDensity]
        simp only [one_pow, one_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hlogLe, heq]))
      calc
        L w*ψ w ≤ L w := by calc
          L w*ψ w ≤ L w*1 := by gcongr; exact hψ1 w
          _ = _ := mul_one _
        _ ≤ ρ*Lk w := hLw
        _ ≤ e*ψ w + ρ*Lk w := le_add_self
  refine (lintegral_mono_ae hpoint).trans_eq ?_
  have hψe : Measurable (fun w => e * ψ w) := measurable_const.mul hψ
  rw [lintegral_add_left hψe, lintegral_const_mul _ hψ,
    lintegral_const_mul _ hLk, show (∫⁻ w, Lk w ∂Q) = 1 from hone, mul_one]

def boundedLossEnergyThreshold (ρ : ℝ) : ℝ := (1+2*Real.log (1/ρ))⁻¹

theorem boundedLossEnergyThreshold_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < boundedLossEnergyThreshold ρ ∧ boundedLossEnergyThreshold ρ < 2 := by
  have hh : 1 < 1/ρ := (lt_div_iff₀ hρ).mpr (by simpa using hρ1)
  have hl := Real.log_pos hh
  unfold boundedLossEnergyThreshold
  have hpos : 0 < 1+2*Real.log (1/ρ) := by linarith
  refine ⟨inv_pos.mpr hpos, ?_⟩
  rw [← one_div]
  exact (div_lt_iff₀ hpos).mpr (by linarith)

theorem boundedLoss_tail_at_source_threshold {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    let u := boundedLossEnergyThreshold ρ
    Real.exp (-(1-u/2)^2/(2*u)) ≤ ρ := by
  let u := boundedLossEnergyThreshold ρ
  have hu := (boundedLossEnergyThreshold_bounds hρ hρ1).1
  have hlog : Real.log (1/ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  have hi : u⁻¹ = 1+2*Real.log (1/ρ) := by simp [u,boundedLossEnergyThreshold]
  have he : -(1-u/2)^2/(2*u) = 1/2-u⁻¹/2-u/8 := by
    field_simp [show u ≠ 0 from hu.ne']
    ring
  change Real.exp (-(1-u/2)^2/(2*u)) ≤ ρ
  rw [← Real.exp_log hρ]
  exact Real.exp_le_exp.mpr (by rw [he,hi,hlog]; linarith)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- The bounded-loss inequality on the actual tilted space, from the actual
terminal Itô integral and stochastic exponential normalization. -/
theorem filteredTilt_bounded_loss
    (hB : IsFilteredBrownianPath hab F Q B)
    (Θ : Icc a b → Ω → EuclideanSpace ℝ ι) (hΘ : IsProgressive F Θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖Θ t ω‖ ≤ K)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcap : K^2*(b-a) ≤ boundedLossEnergyThreshold ρ)
    (ψ : Ω → ℝ≥0∞) (hψ : Measurable ψ) (hψ1 : ∀ ω, ψ ω ≤ 1) :
    (∫⁻ w, ψ w ∂filteredEndpointTiltedMeasure hB Θ hΘ hK hb 1) ≤
      ENNReal.ofReal (Real.exp 1)*(∫⁻ w, ψ w ∂Q) + ENNReal.ofReal ρ := by
  let : IsProbabilityMeasure Q := hB.probability
  let I := fun w => filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := Θ)
    (htheta := hΘ) (hK := hK) (hbound := hb) hB w
  let A := filteredFieldEnergy (a := a) (b := b) (intervalZero Θ)
  let u := boundedLossEnergyThreshold ρ
  have hI : Measurable I := (Lp.stronglyMeasurable (filteredEndpointIto
    (F := F) (hab := hab) (Q := Q) (theta := Θ) (htheta := hΘ) (hK := hK) (hbound := hb) hB)).measurable
  have hprog := measurable_intervalZero Θ (measurable_process F hab Θ hΘ)
  have hA : Measurable A := (hprog.norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable
  have hb' : ∀ t ∈ Icc a b, ∀ w, ‖intervalZero Θ t w‖ ≤ K := by
    intro t ht w
    simpa [intervalZero, ht] using hb ⟨t,ht⟩ w
  have ha : ∀ᵐ w ∂Q, A w ≤ u := Filter.Eventually.of_forall fun w =>
    (filteredFieldEnergy_bounds hab (intervalZero Θ) hprog K hK hb' w).2.trans hcap
  obtain ⟨hu,hu2⟩ := boundedLossEnergyThreshold_bounds hρ hρ1
  let k := (1-u/2)/u+1
  have hn := filteredEndpointExponential_normalization hB Θ hΘ hK hb k
  have he : (∫⁻ w, exponentialDensity I A k w ∂Q) = 1 := by
    change (∫⁻ w, ENNReal.ofReal (filteredEndpointExponential hB Θ hΘ hK hb k w) ∂Q) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1
      (Filter.Eventually.of_forall fun w => (filteredEndpointExponential_pos hB Θ hΘ hK hb k w).le),
      hn.2.1, ENNReal.ofReal_one]
  apply (boundedLoss_of_deterministic_energy Q I A hI hA u hu hu2 ha he ψ hψ hψ1).trans
  have hbnd := ENNReal.ofReal_le_ofReal (boundedLoss_tail_at_source_threshold hρ hρ1)
  exact add_le_add le_rfl hbnd

/-- Apply the estimate to any measured observation of the same path. To use
it for exact-score clipping, it remains to identify the tilted image with
the clipped solution via the compensated Brownian driver. -/
theorem filteredTilt_path_bounded_loss
    (hB : IsFilteredBrownianPath hab F Q B)
    (Θ : Icc a b → Ω → EuclideanSpace ℝ ι) (hΘ : IsProgressive F Θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖Θ t ω‖ ≤ K)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcap : K^2*(b-a) ≤ boundedLossEnergyThreshold ρ)
    {Path : Type*} [MeasurableSpace Path] (Z : Ω → Path) (hZ : Measurable Z)
    (ψ : Path → ℝ≥0∞) (hψ : Measurable ψ) (hψ1 : ∀ w, ψ w ≤ 1) :
    (∫⁻ w, ψ w ∂(filteredEndpointTiltedMeasure hB Θ hΘ hK hb 1).map Z) ≤
      ENNReal.ofReal (Real.exp 1)*(∫⁻ w, ψ w ∂Q.map Z) + ENNReal.ofReal ρ := by
  rw [lintegral_map hψ hZ, lintegral_map hψ hZ]
  exact filteredTilt_bounded_loss hB Θ hΘ hK hb hρ hρ1 hcap
    (ψ ∘ Z) (hψ.comp hZ) (fun w => hψ1 (Z w))

/-- The physical normalization of the prescribed per-time clipping bound. -/
theorem clipped_noise_energy_budget {η R h : ℝ} (hη : 0 < η) :
    (R/Real.sqrt (2*η))^2 * h = h*R^2/(2*η) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  ring

end SqrtDiffusion.Corrector.November
