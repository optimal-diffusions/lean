import SqrtDiffusion.Legacy.Diffusion.ReverseDriftMeshEnergy
import SqrtDiffusion.Diffusion.QuadraticExpectation

/-! # Actual Brownian, state and mixed quadratic mesh energies

Finite Brownian L2 bounds and the genuine drift L1 limit suffice. No
independence across cells and no fourth moment of the initial label is used.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped Topology ENNReal BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def dyadicBrownianEnergy (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : ℝ :=
  brownianQuadraticSum (fun k : Fin (2^n) => dyadicMeshTime s t hst n k.castSucc)
    (fun k : Fin (2^n) => dyadicMeshTime s t hst n k.succ) ω

omit [MeasurableSpace H] in
theorem dyadicBrownianEnergy_nonneg (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : 0 ≤ dyadicBrownianEnergy s t hst n ω :=
by
  unfold dyadicBrownianEnergy brownianQuadraticSum
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem memLp_dyadicBrownianEnergy_two (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    MemLp (dyadicBrownianEnergy (ι := ι) s t hst n) 2 (μ.prod (vectorPathLaw hab ι)) :=
  memLp_brownianQuadraticSum_two (ι := ι) (H := H) hab μ _ _

theorem eLpNorm_dyadicBrownianEnergy_two_le (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    eLpNorm (dyadicBrownianEnergy (ι := ι) s t hst n) 2 (μ.prod (vectorPathLaw hab ι)) ≤
      ENNReal.ofReal (Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val)) := by
  have ho (k : Fin (2^n)) : dyadicMeshTime s t hst n k.castSucc ≤ dyadicMeshTime s t hst n k.succ :=
    monotone_dyadicMeshPoint hst n (Nat.le_succ k.val)
  have hs : (∑ k : Fin (2^n), ((dyadicMeshTime s t hst n k.succ).val-
      (dyadicMeshTime s t hst n k.castSucc).val)) = t.val-s.val := by
    change (∑ k : Fin (2^n), (dyadicMeshPoint s.val t.val n (k.val+1)-dyadicMeshPoint s.val t.val n k.val)) = _
    simpa only [dyadicMeshPoint_succ_sub] using sum_dyadicMeshWidth s.val t.val n
  unfold dyadicBrownianEnergy
  simpa only [hs] using eLpNorm_brownianQuadraticSum_two_le (ι := ι) (H := H) hab μ
    (fun k : Fin (2^n) => dyadicMeshTime s t hst n k.castSucc)
    (fun k : Fin (2^n) => dyadicMeshTime s t hst n k.succ) ho

theorem integral_dyadicBrownianEnergy_sq_le (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∫ ω, (dyadicBrownianEnergy (ι := ι) s t hst n ω)^2 ∂μ.prod (vectorPathLaw hab ι)) ≤
      (Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val))^2 :=
  integral_sq_le_of_eLpNorm_two_le (memLp_dyadicBrownianEnergy_two (ι := ι) (H := H) hab μ s t hst n)
    (by have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst; positivity) (eLpNorm_dyadicBrownianEnergy_two_le (ι := ι) (H := H) hab μ s t hst n)

theorem integral_dyadicBrownianEnergy_le (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∫ ω, dyadicBrownianEnergy (ι := ι) s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) ≤
      Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val) := by
  have hc := integral_mul_le_sqrt_of_memLp_two (memLp_dyadicBrownianEnergy_two (ι := ι) (H := H) hab μ s t hst n)
    (memLp_const (1:ℝ)) (dyadicBrownianEnergy_nonneg (ι := ι) (H := H) s t hst n) (fun _ => by norm_num)
  have hb : (∫ ω, dyadicBrownianEnergy (ι := ι) s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) ≤
      Real.sqrt (∫ ω, (dyadicBrownianEnergy (ι := ι) s t hst n ω)^2 ∂μ.prod (vectorPathLaw hab ι)) := by
    simpa using hc
  apply hb.trans
  exact Real.sqrt_le_iff.mpr ⟨by have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst; positivity,integral_dyadicBrownianEnergy_sq_le (ι := ι) (H := H) hab μ s t hst n⟩

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseDyadicStateEnergy (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), ‖reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.succ) ω-
    reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω‖^2

omit [MeasurableSpace H] in
theorem reverseDyadicStateEnergy_nonneg (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : 0 ≤ reverseDyadicStateEnergy prior hD hm heta hab x s t hst n ω :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem integrable_reverseDyadicStateEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (reverseDyadicStateEnergy prior hD hm heta hab x s t hst n) (μ.prod (vectorPathLaw hab ι)) :=
  integrable_finsetSum _ (fun k _ =>
    ((memLp_reverseHistoryValue_two prior hD hm heta hab x μ hx hx2 (dyadicMeshTime s t hst n k.succ)).sub
      (memLp_reverseHistoryValue_two prior hD hm heta hab x μ hx hx2 (dyadicMeshTime s t hst n k.castSucc))).integrable_norm_pow (by norm_num))

def reverseDyadicMixedEnergy (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), ‖reverseDriftIncrement prior hD hm heta hab x
    (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖*
      ‖brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖

omit [MeasurableSpace H] in
theorem reverseDyadicStateEnergy_le (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) :
    reverseDyadicStateEnergy prior hD hm heta hab x s t hst n ω ≤
      2*reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω+4*eta*dyadicBrownianEnergy s t hst n ω := by
  have hc (k : Fin (2^n)) :
      ‖reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.succ) ω-
        reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω‖^2 ≤
      2*‖reverseDriftIncrement prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc)
        (dyadicMeshTime s t hst n k.succ) ω‖^2+
      4*eta*‖brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖^2 := by
    rw [reverseHistoryValue_sub prior hD hm heta hab x]
    have hb := norm_add_le (reverseDriftIncrement prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc)
      (dyadicMeshTime s t hst n k.succ) ω) (Real.sqrt (2*eta) •
        brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hroot := Real.sq_sqrt (show 0 ≤ 2*eta by positivity)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hs
    nlinarith [sq_nonneg (‖reverseDriftIncrement prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc)
      (dyadicMeshTime s t hst n k.succ) ω‖-Real.sqrt (2*eta)*
        ‖brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖)]
  rw [reverseDyadicDriftEnergy_eq_sum prior hD hm heta hab x s t hst n]
  unfold reverseDyadicStateEnergy dyadicBrownianEnergy brownianQuadraticSum
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k _ => hc k)

omit [MeasurableSpace H] in
theorem reverseDyadicMixedEnergy_nonneg (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : 0 ≤ reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

omit [MeasurableSpace H] in
theorem reverseDyadicMixedEnergy_le (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) :
    reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω ≤
      Real.sqrt (reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω)*Real.sqrt (dyadicBrownianEnergy s t hst n ω) := by
  rw [reverseDyadicDriftEnergy_eq_sum prior hD hm heta hab x s t hst n]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem integrable_reverseDyadicMixedEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n) (μ.prod (vectorPathLaw hab ι)) :=
  integrable_finsetSum _ (fun k _ =>
    (memLp_reverseDriftIncrement_two prior hD hm heta hab x μ hx hx2
      (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ)).norm.integrable_mul
    ((memLp_brownianVectorIncrement_four (ι := ι) (H := H) hab μ (dyadicMeshTime s t hst n k.castSucc)
      (dyadicMeshTime s t hst n k.succ)).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).norm)

theorem integral_reverseDyadicMixedEnergy_le (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∫ ω, reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) ≤
      Real.sqrt (∫ ω, reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω ∂μ.prod (vectorPathLaw hab ι))*
      Real.sqrt (∫ ω, dyadicBrownianEnergy s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) := by
  have hA := integrable_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst n
  have hB := (memLp_dyadicBrownianEnergy_two (ι := ι) (H := H) hab μ s t hst n).integrable (by norm_num)
  have hA0 (ω : H × VectorPath a b ι) : 0 ≤ reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω :=
    dyadicDriftEnergy_nonneg _ _ _ _
  have hB0 := dyadicBrownianEnergy_nonneg (ι := ι) (H := H) s t hst n
  have hAr := memLp_sqrt_of_integrable_nonneg hA hA0
  have hBr := memLp_sqrt_of_integrable_nonneg hB hB0
  apply (integral_mono (integrable_reverseDyadicMixedEnergy prior hD hm heta hab x μ hx hx2 s t hst n)
    (hAr.integrable_mul hBr) (reverseDyadicMixedEnergy_le prior hD hm heta hab x s t hst n)).trans
  have hc := integral_mul_le_sqrt_of_memLp_two hAr hBr (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  simpa only [Pi.mul_apply,Real.sq_sqrt (hA0 _),Real.sq_sqrt (hB0 _)] using hc

theorem tendsto_integral_reverseDyadicMixedEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 0) := by
  have hupper (n : ℕ) : (∫ ω, reverseDyadicMixedEnergy prior hD hm heta hab x s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)) ≤
      Real.sqrt (∫ ω, reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω ∂μ.prod (vectorPathLaw hab ι))*
      Real.sqrt (Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val)) :=
    (integral_reverseDyadicMixedEnergy_le prior hD hm heta hab x μ hx hx2 s t hst n).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_dyadicBrownianEnergy_le (ι := ι) (H := H) hab μ s t hst n))
        (Real.sqrt_nonneg _))
  apply squeeze_zero (fun n => integral_nonneg (reverseDyadicMixedEnergy_nonneg prior hD hm heta hab x s t hst n)) hupper
  simpa only [Real.sqrt_zero,zero_mul,Function.comp_apply] using
    ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_integral_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst)).mul_const
        (Real.sqrt (Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val)))

end SqrtDiffusion.Diffusion
