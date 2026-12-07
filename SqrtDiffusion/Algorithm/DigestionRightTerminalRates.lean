import SqrtDiffusion.Algorithm.DigestionRightCounted
import SqrtDiffusion.Algorithm.DigestionNativeTerminalLedger

/-! End-to-end transfer from the verified history estimates to the exact
right-cell oracle executable. Count and terminal law are about the very
same actual right-cell tape. The remaining source calibration is explicit. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath

namespace SqrtDiffusion.Algorithm.Digestion

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem hellinger_congr_second {A : Type*} [MeasurableSpace A]
    {P Q R : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (h : Q = R) : squaredHellinger P Q = squaredHellinger P R := by
  subst R
  rfl

theorem tv_le_of_square_budget {A : Type*} [MeasurableSpace A]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (h : squaredHellinger Q P ≤ ε^2+u^2) :
    totalVariationDistance P Q ≤ ε+u := by
  rw [squaredHellinger_comm] at h
  have hg : ε^2+u^2 ≤ (ε+u)^2 := by nlinarith [mul_nonneg hε hu]
  exact (totalVariationDistance_le_sqrt_squaredHellinger P Q).trans
    ((Real.sqrt_le_sqrt (h.trans hg)).trans_eq (Real.sqrt_sq (add_nonneg hε hu)))

theorem hellinger_le_of_square_budget {A : Type*} [MeasurableSpace A]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (h : squaredHellinger P Q ≤ ε^2+u^2) :
    Real.sqrt (squaredHellinger P Q) ≤ ε+u := by
  have hg : ε^2+u^2 ≤ (ε+u)^2 := by nlinarith [mul_nonneg hε hu]
  exact (Real.sqrt_le_sqrt (h.trans hg)).trans_eq (Real.sqrt_sq (add_nonneg hε hu))

set_option synthInstance.maxSize 1024 in
theorem ProgramConfig.right_counted_sampler_terminal_hellinger_sq (c : ProgramConfig)
    (d N J q : ℕ) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (hη1 : c.eta ≤ 1)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior] (δ : ℝ)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    {ε εsc : ℝ}
    (hCount : (c.cap N J*(1+q+c.Jp*c.m+c.order):ℕ) ≤
      ((Real.sqrt c.ds+c.eta*c.ds)*c.ell^6:ℝ)) :
    let L := c.nativeCountedSampler d N J q hab hN hm hr
    let S := c.nativeCountedSamplerRight d N J q hab hN hm hr
    let : IsProbabilityMeasure (L.outputLaw score) := L.outputProbability score hs
    let : IsProbabilityMeasure (S.outputLaw score) := S.outputProbability score hs
    squaredHellinger (gaussianVarianceTarget prior δ) (L.outputLaw score) ≤
        ε^2+(εsc/Real.sqrt c.eta*c.ell^3)^2 →
    (∀ w y trace, Replies (S.program w) y trace →
      (trace.length:ℝ) ≤ (Real.sqrt c.ds+c.eta*c.ds)*c.ell^6) ∧
    squaredHellinger (gaussianVarianceTarget prior δ) (S.outputLaw score) ≤
      ε^2+(εsc/Real.sqrt c.eta*c.ell^3)^2 := by
  intro L S hL hS h
  constructor
  · intro w y trace ht
    have h := c.nativeSamplerRight_trace_bound d N J q hab hN hm hr w ht
    exact (show (trace.length:ℝ) ≤ ((c.cap N J*(1+q+c.Jp*c.m+c.order):ℕ):ℝ) from
      by exact_mod_cast h).trans hCount
  · have hsame : S.outputLaw score = L.outputLaw score :=
      c.nativeSamplerRight_output_law_eq d N J q hab hN hm hr hη1 score
    exact (hellinger_congr_second (P := gaussianVarianceTarget prior δ) hsame).le.trans h

set_option synthInstance.maxSize 1024 in
theorem ProgramConfig.right_counted_sampler_terminal_rates (c : ProgramConfig)
    (d N J q : ℕ) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hℓ : 0 ≤ c.ell)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior] (δ : ℝ)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    {ε εsc : ℝ} (hε : 0 ≤ ε) (hsc : 0 ≤ εsc)
    (hCount : (c.cap N J*(1+q+c.Jp*c.m+c.order):ℕ) ≤
      ((Real.sqrt c.ds+c.eta*c.ds)*c.ell^6:ℝ)) :
    let L := c.nativeCountedSampler d N J q hab hN hm hr
    let S := c.nativeCountedSamplerRight d N J q hab hN hm hr
    let : IsProbabilityMeasure (L.outputLaw score) := L.outputProbability score hs
    let : IsProbabilityMeasure (S.outputLaw score) := S.outputProbability score hs
    squaredHellinger (gaussianVarianceTarget prior δ) (L.outputLaw score) ≤
        ε^2+(εsc/Real.sqrt c.eta*c.ell^3)^2 →
    (∀ w y trace, Replies (S.program w) y trace →
      (trace.length:ℝ) ≤ (Real.sqrt c.ds+c.eta*c.ds)*c.ell^6) ∧
    totalVariationDistance (S.outputLaw score) (gaussianVarianceTarget prior δ) ≤
      ε+εsc/Real.sqrt c.eta*c.ell^3 := by
  intro L S hL hS h
  have H := c.right_counted_sampler_terminal_hellinger_sq d N J q hab hN hm hr
    hη1 prior δ score hs hCount h
  exact ⟨H.1,tv_le_of_square_budget _ _ hε (by positivity) H.2⟩

end SqrtDiffusion.Algorithm.Digestion
