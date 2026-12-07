import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.HellingerRestriction
import Mathlib.Tactic.Linarith

/-!
The bounded-loss Hellinger transfer and the comparison through the
exact-score clipped diffusion, as used in the November upper draft.
The path-law Girsanov and stopped-energy comparisons are inputs to the
last theorem, not asserted by this measure-level module.
-/

open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Corrector.NovemberClipped
open SqrtDiffusion.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual expectation transfer for a nonnegative bounded path loss. This
does not require the measures to be mutually absolutely continuous. -/
theorem bounded_loss_le
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (loss : Ω → ℝ) (hloss : Measurable loss) {B : ℝ}
    (h0 : ∀ x, 0 ≤ loss x) (hB : ∀ x, loss x ≤ B) :
    (∫ x, loss x ∂Q) ≤ 2 * (∫ x, loss x ∂P) + 2 * B * squaredHellinger P Q := by
  let ρ := P+Q
  let p := fun x => (P.rnDeriv ρ x).toReal
  let q := fun x => (Q.rnDeriv ρ x).toReal
  let d := fun x => (sqrtDensity P ρ x-sqrtDensity Q ρ x)^2
  have hpac : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hqac : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hp : Integrable p ρ := by
    simpa only [p, sqrtDensity_sq] using (memLp_sqrtDensity P ρ).integrable_sq
  have hq : Integrable q ρ := by
    simpa only [q, sqrtDensity_sq] using (memLp_sqrtDensity Q ρ).integrable_sq
  have hd : Integrable d ρ := integrable_sq_sub_sqrtDensity P Q ρ
  have hMul (u : Ω → ℝ) (hu : Integrable u ρ) (hu0 : ∀ x, 0 ≤ u x) :
      Integrable (fun x => u x * loss x) ρ := by
    apply (hu.const_mul B).mono'
      (hu.aestronglyMeasurable.mul hloss.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by
      change ‖u x * loss x‖ ≤ B * u x
      rw [Real.norm_of_nonneg (mul_nonneg (hu0 x) (h0 x)), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (hu0 x)
  have hip := (hMul p hp fun _ => ENNReal.toReal_nonneg).const_mul 2
  have hiq := hMul q hq fun _ => ENNReal.toReal_nonneg
  have hid := hd.const_mul (2*B)
  have hlocal :
      (∫ x, q x * loss x ∂ρ) ≤
        ∫ x, 2 * (p x * loss x) + (2*B) * d x ∂ρ := by
    apply integral_mono hiq (hip.add hid)
    intro x
    have hpx : p x = sqrtDensity P ρ x ^ 2 := (sqrtDensity_sq P ρ x).symm
    have hqx : q x = sqrtDensity Q ρ x ^ 2 := (sqrtDensity_sq Q ρ x).symm
    have hbasic : q x ≤ 2*p x+2*d x := by
      dsimp [d]
      rw [hpx, hqx]
      nlinarith [sq_nonneg (2*sqrtDensity P ρ x-sqrtDensity Q ρ x)]
    calc
      q x * loss x ≤ (2*p x+2*d x) * loss x :=
        mul_le_mul_of_nonneg_right hbasic (h0 x)
      _ = 2*(p x*loss x)+2*d x*loss x := by ring
      _ ≤ 2*(p x*loss x)+(2*B)*d x := by
        have hed : 0 ≤ d x := sq_nonneg _
        have hm := mul_le_mul_of_nonneg_left (hB x) (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hed)
        nlinarith
  rw [integral_add hip hid, integral_const_mul, integral_const_mul] at hlocal
  change (∫ x, (Q.rnDeriv ρ x).toReal * loss x ∂ρ) ≤
    2*(∫ x, (P.rnDeriv ρ x).toReal * loss x ∂ρ) + (2*B)*squaredHellinger P Q at hlocal
  rwa [integral_toReal_rnDeriv_mul hqac, integral_toReal_rnDeriv_mul hpac] at hlocal

theorem squaredHellinger_le_two_bridge
    (P R Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] :
    squaredHellinger P Q ≤ 2*squaredHellinger P R + 2*squaredHellinger R Q := by
  have ht := sqrt_squaredHellinger_triangle P R Q
  have hs := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (squaredHellinger P Q))
  have hsq := mul_le_mul_of_nonneg_left ht
    (add_nonneg (Real.sqrt_nonneg (squaredHellinger P R))
      (Real.sqrt_nonneg (squaredHellinger R Q)))
  have hPR := Real.sq_sqrt (squaredHellinger_nonneg P R)
  have hRQ := Real.sq_sqrt (squaredHellinger_nonneg R Q)
  have hPQ := Real.sq_sqrt (squaredHellinger_nonneg P Q)
  nlinarith [sq_nonneg (Real.sqrt (squaredHellinger P R) - Real.sqrt (squaredHellinger R Q))]

/-- The learned-score comparison from the unclipped exact law. The
quantity `loss` is the scaled squared drift difference of the two clipped
laws; `hGirsanov` is precisely the Hellinger/KL drift-energy input. -/
theorem compare_through_exact_clipping
    (P R Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q] (loss : Ω → ℝ) (hloss : Measurable loss)
    {B Etrue : ℝ}
    (h0 : ∀ x, 0 ≤ loss x) (hB : ∀ x, loss x ≤ B)
    (hGirsanov : squaredHellinger R Q ≤ (∫ x, loss x ∂R)/4)
    (hExactEnergy : (∫ x, loss x ∂P) ≤ Etrue) :
    squaredHellinger P Q ≤ (2+B)*squaredHellinger P R + Etrue := by
  have ht := squaredHellinger_le_two_bridge P R Q
  have htransfer := bounded_loss_le P R loss hloss h0 hB
  linarith

/-- The capped overflow is the loss passed to the Gaussian bounded-loss
comparison. The unbounded overflow itself is never passed to that theorem. -/
def cappedOverflow (overflow : Ω → ℝ) (x : Ω) : ℝ :=
  min 1 (overflow x / 2)

theorem clipped_to_exact_from_gaussian
    (G P R : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] (overflow : Ω → ℝ)
    (hMeas : Measurable overflow) (h0 : ∀ x, 0 ≤ overflow x)
    (hInt : Integrable overflow G) {ρ : ℝ}
    (hBounded : (∫ x, cappedOverflow overflow x ∂R) ≤
      Real.exp 1 * (∫ x, cappedOverflow overflow x ∂G) + ρ)
    (hStoppedEnergy : squaredHellinger P R ≤
      (9/2) * (∫ x, cappedOverflow overflow x ∂R)) :
    squaredHellinger P R ≤
      (9/4)*Real.exp 1*(∫ x, overflow x ∂G)+(9/2)*ρ := by
  have hCappedMeas : Measurable (cappedOverflow overflow) :=
    measurable_const.min (hMeas.div_const 2)
  have hcapG : Integrable (cappedOverflow overflow) G := by
    apply (integrable_const (1:ℝ)).mono' hCappedMeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖min (1:ℝ) (overflow x / 2)‖ ≤ 1
      rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (h0 x) (by norm_num)))]
      exact min_le_left _ _
  have hcomp : (∫ x, cappedOverflow overflow x ∂G) ≤
      (∫ x, overflow x ∂G)/2 := by
    rw [← integral_div]
    exact integral_mono hcapG (hInt.div_const _) (fun _ => min_le_right _ _)
  have h := mul_le_mul_of_nonneg_left hcomp (Real.exp_pos 1).le
  nlinarith only [h, hBounded, hStoppedEnergy]

/-- Measure-level localization for the manuscript's capped drift comparison.
`T` is the stopped-then-reverted law, so the restriction hypothesis must be
proved by the stochastic construction. This lemma derives the full-path
bound from that hypothesis and the stopped Hellinger energy bound. -/
theorem capped_hellinger_of_stopped
    (P Q T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure T] (energy : Ω → ℝ)
    (hMeas : Measurable energy) (h0 : ∀ x, 0 ≤ energy x)
    (hAgree : Q.restrict {x | energy x < 1} = T.restrict {x | energy x < 1})
    (hStop : squaredHellinger P T ≤ (∫ x, min 1 (energy x) ∂P)/2) :
    squaredHellinger P Q ≤ (9/2)*(∫ x, min 1 (energy x) ∂P) := by
  let safe := {x | energy x < 1}
  have hs : MeasurableSet safe := measurableSet_lt hMeas measurable_const
  have hE : P.real safeᶜ ≤ ∫ x, min 1 (energy x) ∂P := by
    have hMeasCap : Measurable (fun x => min 1 (energy x)) := measurable_const.min hMeas
    have hIntCap : Integrable (fun x => min 1 (energy x)) P := by
      apply (integrable_const (1:ℝ)).mono' hMeasCap.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min zero_le_one (h0 x))]
        exact min_le_left _ _
    rw [← show (∫ x, safeᶜ.indicator (fun _ => (1:ℝ)) x ∂P) = P.real safeᶜ by
      rw [integral_indicator hs.compl]
      simp]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hs.compl) hIntCap
    intro x
    by_cases hx : x ∈ safeᶜ
    · rw [Set.indicator_of_mem hx]
      have he : 1 ≤ energy x := le_of_not_gt hx
      simp [min_eq_left he]
    · rw [Set.indicator_of_notMem hx]
      exact le_min zero_le_one (h0 x)
  have hcomp := squaredHellinger_le_three_of_restrict_eq P Q P T safe hs rfl hAgree
  linarith

end SqrtDiffusion.Corrector.NovemberClipped
