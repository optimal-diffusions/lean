import SqrtDiffusion.Simulation.PhysicalTimeForwardIntegrability
import SqrtDiffusion.Algorithm.V3GeneralDensity

/-!
# Transport of the existing no-smallness forward equation

The density used here is the existing general prefix-conditional density. This
file changes its clock and affine spatial coordinates; it constructs no second
stochastic target and assumes no target/series identity.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Algorithm.V3General
open OneCoin

/-- Affine/time transport of a density in the existing elapsed heat clock. -/
def transportDensity (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d) (s : ℝ)
    (r : ℝ → E d → ℝ) (t : ℝ) (y : E d) : ℝ :=
  physicalJacobian d alpha t * r (elapsedClock eta alpha s t) (toReduced d alpha gamma t y)

lemma elapsedClock_mem_Ioo {eta alpha s t u : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) :
    elapsedClock eta alpha s u ∈ Ioo 0 (elapsedClock eta alpha s t) ↔ u ∈ Ioo s t := by
  simp only [mem_Ioo,elapsedClock]
  constructor
  · intro hu
    have h0 := (mul_pos_iff_of_pos_left heta).mp hu.1
    have h1 := (mul_lt_mul_iff_right₀ heta).mp hu.2
    exact ⟨(strictMono_bdClock halpha).lt_iff_lt.mp (sub_pos.mp h0),
      (strictMono_bdClock halpha).lt_iff_lt.mp (by linarith)⟩
  · intro hu
    exact ⟨mul_pos heta (sub_pos.mpr (strictMono_bdClock halpha hu.1)),
      mul_lt_mul_of_pos_left (sub_lt_sub_right (strictMono_bdClock halpha hu.2) _) heta⟩

lemma elapsedClock_sub (eta alpha s u t : ℝ) :
    elapsedClock eta alpha s t-elapsedClock eta alpha s u = elapsedClock eta alpha u t := by
  unfold elapsedClock
  ring

section Drift
variable {d : ℕ} {H : Type*}
variable {eta alpha h s t u : ℝ}
variable (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)

/-- Time-Jacobian cancellation with the exact old reduced drift. -/
lemma reduced_forward_factor_transport (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (hu : u ∈ Icc 0 h) (hut : u < t) (label : H) (z y : E d) :
    physicalJacobian d alpha t * clockJacobian eta alpha u *
      heatForwardFactor d (elapsedClock eta alpha s t-elapsedClock eta alpha s u)
        (cutForwardDrift eta (reducedDrift alpha h gamma f) (bdClock alpha s) label
          (elapsedClock eta alpha s u) (toReduced d alpha (gamma label) u z))
        (toReduced d alpha (gamma label) u z) (toReduced d alpha (gamma label) t y) =
      referenceForwardFactor d eta alpha (gamma label) u t (f label u z) z y := by
  have hc : bdClock alpha s + elapsedClock eta alpha s u / eta = bdClock alpha u := by
    rw [elapsedClock,mul_div_cancel_left₀ _ heta.ne']
    ring
  have hf : cutForwardDrift eta (reducedDrift alpha h gamma f) (bdClock alpha s) label
      (elapsedClock eta alpha s u) (toReduced d alpha (gamma label) u z) =
        (eta⁻¹ * Real.exp (-alpha*u)) • f label u z := by
    rw [cutForwardDrift,cutStateDrift,hc,reducedDrift_clock halpha hu]
    change eta⁻¹ • (Real.exp (-alpha*u) • f label u
      (fromReduced d alpha (gamma label) u (toReduced d alpha (gamma label) u z))) = _
    rw [fromReduced_toReduced,smul_smul]
  have he : Real.exp (2*alpha*u) * Real.exp (-alpha*u) = Real.exp (alpha*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hf,elapsedClock_sub,referenceForwardFactor_eq_transported_heat d heta halpha hut]
  simp only [heatForwardFactor,real_inner_smul_left,clockJacobian]
  rw [← he]
  field_simp [heta.ne']

/-- The old source product integral becomes the literal physical forward
integral. Its integrability premise is supplied by the old no-smallness triple
theorem in the target application below. -/
theorem driftForwardOperator_transport (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ h) (label : H)
    (r : ℝ → E d → ℝ) (y : E d)
    (hi : Integrable (fun q : ℝ × E d => r q.1 q.2 *
      driftForwardKernel d
        (cutForwardDrift eta (reducedDrift alpha h gamma f) (bdClock alpha s) label)
        (elapsedClock eta alpha s t) q.1 q.2 (toReduced d alpha (gamma label) t y))
      (volume.prod volume)) :
    physicalJacobian d alpha t * driftForwardOperator d
      (cutForwardDrift eta (reducedDrift alpha h gamma f) (bdClock alpha s) label)
      r (elapsedClock eta alpha s t) (toReduced d alpha (gamma label) t y) =
      physicalForwardOperator d eta alpha (gamma label) (f label)
        (transportDensity d eta alpha (gamma label) s r) s t y := by
  let F : ℝ → E d → ℝ := fun v x => r v x * driftForwardKernel d
    (cutForwardDrift eta (reducedDrift alpha h gamma f) (bdClock alpha s) label)
    (elapsedClock eta alpha s t) v x (toReduced d alpha (gamma label) t y)
  have hsupport : (∫ v, ∫ x, F v x) =
      ∫ v in Ioo 0 (elapsedClock eta alpha s t), ∫ x, F v x := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by
      by_cases hv : v ∈ Ioo 0 (elapsedClock eta alpha s t)
      · simp only [indicator_of_mem hv]
      · simp only [indicator_of_notMem hv,F,driftForwardKernel,hv,ite_false,mul_zero,integral_zero]
  have htime : (∫ v in Ioo 0 (elapsedClock eta alpha s t), ∫ x, F v x) =
      ∫ u in Ioo s t, clockJacobian eta alpha u * (∫ x, F (elapsedClock eta alpha s u) x) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
      (elapsedClock_pos heta halpha hst).le,← elapsedClock_integral_substitution heta alpha s t]
    rw [intervalIntegral.integral_of_le hst.le,integral_Ioc_eq_integral_Ioo]
    rfl
  rw [driftForwardOperator,integral_prod _ hi]
  change physicalJacobian d alpha t * (∫ v, ∫ x, F v x) = _
  rw [hsupport,htime,← integral_const_mul]
  unfold physicalForwardOperator
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  have huH : u ∈ Icc 0 h := ⟨hs.trans hu.1.le,hu.2.le.trans ht⟩
  rw [← integral_toReduced d alpha (gamma label) u (F (elapsedClock eta alpha s u)),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have hmem := (elapsedClock_mem_Ioo heta halpha).mpr hu
    simp only [F,driftForwardKernel,hmem,ite_true,transportDensity]
    have he := reduced_forward_factor_transport (s := s) gamma f heta halpha huH hu.2 label z y
    calc
      _ = (physicalJacobian d alpha u * r (elapsedClock eta alpha s u)
          (toReduced d alpha (gamma label) u z)) *
          (physicalJacobian d alpha t * clockJacobian eta alpha u *
            heatForwardFactor d (elapsedClock eta alpha s t-elapsedClock eta alpha s u)
              (cutForwardDrift eta (reducedDrift alpha h gamma f) (bdClock alpha s) label
                (elapsedClock eta alpha s u) (toReduced d alpha (gamma label) u z))
              (toReduced d alpha (gamma label) u z) (toReduced d alpha (gamma label) t y)) := by ring
      _ = _ := by rw [he]

end Drift
end SqrtDiffusion.Simulation.PhysicalTime
