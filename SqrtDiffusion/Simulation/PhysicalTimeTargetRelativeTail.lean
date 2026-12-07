import SqrtDiffusion.Simulation.PhysicalTimeRelativeTail
import SqrtDiffusion.Simulation.PhysicalTimeConditionalCoefficient

/-!
# The independently constructed physical target's relative L2 approximation

The coefficient estimate is discharged by the literal full-seed conditional
expectation theorem. The target still enters via its independently established
physical forward equation, measurability and probability-density properties.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

variable (d : ℕ) {eta alpha H beta : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc (0:ℝ) H, Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc (0:ℝ) H, (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc (0:ℝ) H, ∀ᵐ y ∂volume,
      r t y = referenceDensity d eta alpha gamma 0 t (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f r 0 t y)

include heta halpha hb hg hf hfb hr hri hrb heq in
/-- Full physical target-relative tail, with the coefficient estimate proved. -/
theorem physicalForwardTarget_relative_tail (hq : physicalForwardRatio eta H beta < 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) H) (m : ℕ) :
    eLpNorm (fun y =>
      (r t y - physicalForwardPartial d eta alpha gamma f m t y) /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y) 2
      (referenceLaw d eta alpha gamma 0 t (gamma 0)) ≤
      ENNReal.ofReal (physicalForwardRatio eta H beta ^ (m+1) /
        (1-physicalForwardRatio eta H beta)) := by
  exact physicalForwardPartial_relative_tail d heta halpha hb gamma f hg hf
    (fun u _ z => hfb u z) r hr hri hrb heq hq ht
    (fun n => (conditionalSeedCoefficient_eq_ratio_and_bound d n n le_rfl f hf beta hb
      hfb heta halpha t ht gamma hg).2) m

include heta halpha hb hg hf hfb hr hri hrb heq in
/-- Under the explicit physical smallness gate, the genuine relative L2 error
is at most `2^(-m)` and its integrated square is at most `4^(-m)`. -/
theorem physicalForwardTarget_relative_error
    (hs : 2*beta^2*H/eta ≤ 1/128) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) H) (m : ℕ) :
    let v := fun y =>
      (r t y - physicalForwardPartial d eta alpha gamma f m t y) /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y
    let G := referenceLaw d eta alpha gamma 0 t (gamma 0)
    eLpNorm v 2 G ≤ ENNReal.ofReal ((1/2:ℝ)^m) ∧
      Integrable (fun y => (v y)^2) G ∧ (∫ y, (v y)^2 ∂G) ≤ (1/4:ℝ)^m := by
  dsimp only
  have hqe := physicalForwardRatio_le_eighth heta (ht.1.le.trans ht.2) hb hs
  have hq0 := physicalForwardRatio_nonneg eta H hb
  have ht := physicalForwardTarget_relative_tail d heta halpha hb gamma f hg hf hfb
    r hr hri hrb heq (by linarith : physicalForwardRatio eta H beta < 1) ht m
  have htail := ht.trans (ENNReal.ofReal_le_ofReal (geometric_remainder_le_half hq0 hqe m))
  refine ⟨htail,?_⟩
  have hi := integral_sq_le_of_relative_norm_two_le _ _ ((1/2:ℝ)^m) (by positivity) htail
  refine ⟨hi.1,hi.2.trans_eq ?_⟩
  rw [pow_two,← mul_pow]
  norm_num

end SqrtDiffusion.Simulation.PhysicalTime
