import SqrtDiffusion.November.PersistenceScheduledLaw
import SqrtDiffusion.November.PersistenceClippedAffinity

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Probability SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The regular-start nominal supplier now bounds the scheduled physical
clipped excursion. The only nominal input is the preceding posterior data. -/
theorem persistencePR_nominal_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s T η p ch Cclip L C c k A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : 0<ch) (hL : 1≤L) (he : 0<η) (he1 : η≤1) (hC : 0≤Cclip)
    (small : 3*ch*Cclip^2≤2) (hT : 0<T) (z : E) (hk : 1≤k) (hc' : 0<c) (hA : 0≤A)
    (cal : 8*exp 3*(exp 1*C^2+16/c^2)≤(A/16)^2) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := Cclip*(2*sqrt (η*sh/h))
    ∀ lag : T≤h,
    let nn := hT.le.trans lag
    let hR : 0≤R := (persistence_schedule_energy hp hc (lt_of_lt_of_le zero_lt_one hL) he hC lag small).1
    WindowNominalData π₀ (regularStartAffineEndpoint π₀ hD hm s h nn η T z) (s+T) k c C L →
    (persistencePR π₀ hD hm s h η R h nn hR nn z).real
      {w | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨T,hT.le,lag⟩))}≤exp (1-k)+exp (-p) := by
  intro sh h R lag nn hR data
  have comp := persistencePR_scheduled_high (s:=s) (K:=A*L/16) π₀ hD hm hp hc (lt_of_lt_of_le zero_lt_one hL) he he1 hC small hT z lag
  have nominal := window_nominal_endpoint_tail π₀ (memLp_prior_of_nn_moment π₀ hm) _ hk hc' hL hA cal data
  rw [sub_eq_add_neg,exp_add]
  exact comp.trans (add_le_add (mul_le_mul_of_nonneg_left nominal (exp_pos 1).le) le_rfl)

/-- Physical pathwise normalized exact-to-clipped drift energy in
eq:clipping-overflow-functional, with the factor 1/2 used by the comparison. -/
theorem physical_exact_clipped_energy (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s η R T : ℝ) (hH : 0≤H) (hR : 0≤R) (z : E) (x : ℝ → E) :
    let F := persistenceForce π₀ hD hm s H η hH z
    let g := fun r => (1+η) • posteriorMean π₀ (s+r) (x r)-F r
    let exact := fun r => reverseDrift π₀ η (s+r) (x r)
    let clipped := fun r => persistencePhysicalDrift π₀ hD hm s H η R hH z r (x r)
    (1/(2*η))*(∫ r in (0:ℝ)..T,‖exact r-clipped r‖^2)=
      ((1/η)*(∫ r in (0:ℝ)..T,max (‖g r‖-R) 0^2))/2 := by
  intro F g exact clipped
  have diff r : exact r-clipped r=g r-windowClip R (g r) := by
    dsimp [exact,clipped,reverseDrift,persistencePhysicalDrift,persistenceClipField,g,F]
    abel
  simp_rw [diff,windowClip_overflow hR]
  ring

/-- A common injective coordinate change preserves unhalved H². -/
theorem physicalHellinger_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : α → β) (inj : MeasurableEmbedding f) :
    letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff inj.measurable.aemeasurable).mpr inferInstance
    letI : IsProbabilityMeasure (Q.map f) := (Measure.isProbabilityMeasure_map_iff inj.measurable.aemeasurable).mpr inferInstance
    squaredHellinger (P.map f) (Q.map f) = squaredHellinger P Q := by
  rw [squaredHellinger,squaredHellinger,←Measure.map_add _ _ inj.measurable,integral_map inj.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [inj.rnDeriv_map P (P+Q),inj.rnDeriv_map Q (P+Q)] with x h1 h2
  simp only [sqrtDensity,h1,h2]

/-- Absolute coordinates for a positive physical Euler cell. The common
centre may include its cached affine Euler update. -/
def physicalEulerLaw (base : E) (σ : ℝ) (a : E) : Measure E :=
  (physicalGaussianShift a).map (fun x => base+σ • x)

instance physicalEulerLaw_prob (base : E) (σ : ℝ) (a : E) : IsProbabilityMeasure (physicalEulerLaw base σ a) :=
  (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : E => base+σ • x) by fun_prop).aemeasurable).mpr inferInstance

theorem physical_exact_clipped_euler {η Δ R : ℝ} (he : 0<η) (hd : 0<Δ) (hR : 0≤R) (base g : E) :
    let σ := sqrt (2*η*Δ)
    let a := sqrt (Δ/(2*η)) • g
    let b := sqrt (Δ/(2*η)) • windowClip R g
    squaredHellinger (physicalEulerLaw base σ a) (physicalEulerLaw base σ b)=
      2*(1-exp (-(Δ*max (‖g‖-R) 0^2/(16*η)))) ∧
    squaredHellinger (physicalEulerLaw base σ a) (physicalEulerLaw base σ b)≤Δ*max (‖g‖-R) 0^2/(8*η) := by
  intro σ a b
  have pos : σ≠0 := (sqrt_pos.mpr (by positivity)).ne'
  have f : MeasurableEmbedding (fun x : E => base+σ • x) :=
    (show Measurable (fun x : E => base+σ • x) by fun_prop).measurableEmbedding
      (fun _ _ h => smul_right_injective E pos (add_left_cancel h))
  have eq := physicalHellinger_embedding (physicalGaussianShift a) (physicalGaussianShift b) _ f
  change squaredHellinger (physicalEulerLaw base σ a) (physicalEulerLaw base σ b)=_ at eq
  rw [eq]
  exact physical_exact_clipped_cell he hd.le hR g

end SqrtDiffusion.November
