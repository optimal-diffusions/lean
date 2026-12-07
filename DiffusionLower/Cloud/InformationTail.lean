import DiffusionLower.Cloud.InformationLikelihood
import DiffusionLower.SquareRoot.ScalarConcentration

/-! # Uniform tails of the actual posterior information variable -/

open MeasureTheory ProbabilityTheory Metric Set
open OAI.LeanBlast.KLS
open scoped ENNReal Topology

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}
open DiffusionLower.SquareRoot.ScalarConcentration

theorem log_mgf_gaussPotential_quadratic {σ R θ : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hθ : |θ| ≤ 1/2) (c : Euc m) :
    Real.log (∫ y, Real.exp (θ * (gaussPotential c σ y -
      ∫ z, gaussPotential c σ z ∂ballCond c σ R)) ∂ballCond c σ R) ≤
        2 * (m : ℝ) * θ ^ 2 := by
  have ht : θ < 1 := by have := (abs_le.mp hθ).2; linarith
  exact (log_mgf_gaussPotential_ballCond hσ hR ht c).trans
    (by nlinarith [mul_le_mul_of_nonneg_left (neg_log_one_sub_sub_le hθ) (Nat.cast_nonneg m)])

theorem log_mgf_referenceEnergy_ballCond {σ R θ : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (hσ1 : σ ^ 2 ≤ 1) (hθ : |θ| ≤ 1/2) (c : Euc m) :
    Real.log (∫ y, Real.exp (θ * (referenceEnergy y -
      ∫ z, referenceEnergy z ∂ballCond c σ R)) ∂ballCond c σ R) ≤ R ^ 2 * θ ^ 2 := by
  let := isProbabilityMeasure_ballCond hσ hR c
  have hh := log_mgf_centered_le_of_tilted_variance (ballCond c σ R)
    contDiff_referenceEnergy.continuous.measurable
    (integrable_continuous_ballCond hσ hR c contDiff_referenceEnergy.continuous)
    (integrable_exp_mul_continuous_ballCond hσ hR c contDiff_referenceEnergy.continuous)
    (B := 2 * R ^ 2) (fun θ hθ => variance_tilted_referenceEnergy_le hσ hR hσ1 hθ c) hθ
  convert hh using 1
  ring

/-- Actual posterior-potential tails, with the constant used for the common energy bound. -/
theorem gaussPotential_tail_ballCond {σ R v : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hm : 1 ≤ m) (hv : 0 < v) (c : Euc m) :
    (ballCond c σ R).real {y | v < |gaussPotential c σ y -
      ∫ z, gaussPotential c σ z ∂ballCond c σ R|} ≤
      2 * Real.exp (-(1/36) * min (v ^ 2 / (m : ℝ)) v) := by
  let := isProbabilityMeasure_ballCond hσ hR c
  have hc : Continuous (fun y => gaussPotential c σ y -
      ∫ z, gaussPotential c σ z ∂ballCond c σ R) :=
    (contDiff_gaussPotential c σ).continuous.sub continuous_const
  have hcgf : ∀ θ : ℝ, |θ| ≤ 1/2 →
      cgf (fun y => gaussPotential c σ y -
        ∫ z, gaussPotential c σ z ∂ballCond c σ R) (ballCond c σ R) θ ≤
          9 * (m : ℝ) * θ ^ 2 := by
    intro θ hθ
    have hh := log_mgf_gaussPotential_quadratic hσ hR hθ c
    change Real.log _ ≤ _
    exact hh.trans (by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg hm0 (sq_nonneg θ)])
  have hh := two_sided_tail_of_cgf (ballCond c σ R)
    (fun θ _ => integrable_exp_mul_continuous_ballCond hσ hR c hc θ)
    (B := 9) (m := (m : ℝ)) (by norm_num) (by exact_mod_cast hm) hcgf hv
  norm_num at hh
  simpa only [neg_mul] using hh

theorem referenceEnergy_tail_ballCond {σ v : ℝ} (hσ : 0 < σ) (hσ1 : σ ^ 2 ≤ 1)
    (hm : 1 ≤ m) (hv : 0 < v) (c : Euc m) :
    (ballCond c σ (3 * Real.sqrt (m : ℝ))).real {y | v < |referenceEnergy y -
      ∫ z, referenceEnergy z ∂ballCond c σ (3 * Real.sqrt (m : ℝ))|} ≤
      2 * Real.exp (-(1/36) * min (v ^ 2 / (m : ℝ)) v) := by
  have hR : 0 < 3 * Real.sqrt (m : ℝ) := by positivity
  let := isProbabilityMeasure_ballCond hσ hR c
  have hc : Continuous (fun y : Euc m => referenceEnergy y -
      ∫ z, referenceEnergy z ∂ballCond c σ (3 * Real.sqrt (m : ℝ))) :=
    contDiff_referenceEnergy.continuous.sub continuous_const
  have hcgf : ∀ θ : ℝ, |θ| ≤ 1/2 →
      cgf (fun y => referenceEnergy y -
        ∫ z, referenceEnergy z ∂ballCond c σ (3 * Real.sqrt (m : ℝ)))
        (ballCond c σ (3 * Real.sqrt (m : ℝ))) θ ≤ 9 * (m : ℝ) * θ ^ 2 := by
    intro θ hθ
    have hh := log_mgf_referenceEnergy_ballCond hσ hR hσ1 hθ c
    change Real.log (∫ y, Real.exp (θ * (referenceEnergy y -
      ∫ z, referenceEnergy z ∂ballCond c σ (3 * Real.sqrt (m : ℝ))))
        ∂ballCond c σ (3 * Real.sqrt (m : ℝ))) ≤ _
    convert hh using 1
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  have hh := two_sided_tail_of_cgf (ballCond c σ (3 * Real.sqrt (m : ℝ)))
    (fun θ _ => integrable_exp_mul_continuous_ballCond hσ hR c hc θ)
    (B := 9) (m := (m : ℝ)) (by norm_num) (by exact_mod_cast hm) hcgf hv
  norm_num at hh
  simpa only [neg_mul] using hh

/-- The actual centered information tail is contained in the two energy tails. -/
theorem information_tail_subset_energies (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) (v : ℝ) :
    {y | v < |Dense.information m t x y -
      ∫ z, Dense.information m t x z ∂posterior m t x|} ⊆
      {y | v/2 < |gaussPotential (postCenter t x) (postScale t) y -
        ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x|} ∪
      {y | v/2 < |referenceEnergy y - ∫ z, referenceEnergy z ∂posterior m t x|} := by
  intro y hy
  simp only [mem_ofPred_eq] at hy
  rw [centered_information_eq_energies hm ht x y] at hy
  have ha := abs_add_le
    (-(gaussPotential (postCenter t x) (postScale t) y -
      ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x))
    (referenceEnergy y - ∫ z, referenceEnergy z ∂posterior m t x)
  rw [abs_neg] at ha
  by_cases hV : v/2 < |gaussPotential (postCenter t x) (postScale t) y -
      ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x|
  · exact Or.inl hV
  · right
    change v/2 < _
    have hV' := le_of_not_gt hV
    linarith

/-- `eq:posterior-information-tail`, uniformly over all positive variances and all query points. -/
theorem posterior_information_tail (hm : 1 ≤ m) {t v : ℝ} (ht : 0 < t)
    (hv : 0 < v) (x : Euc m) :
    (posterior m t x).real {y | v < |Dense.information m t x y -
      ∫ z, Dense.information m t x z ∂posterior m t x|} ≤
        4 * Real.exp (-(1/144) * min (v ^ 2 / (m : ℝ)) v) := by
  let := isProbabilityMeasure_posterior ht hm x
  have hR : 0 < 3 * Real.sqrt (m : ℝ) := by positivity
  have hv2 : 0 < v/2 := by positivity
  have hσ1 : postScale t ^ 2 ≤ 1 := by
    rw [postScale_sq ht]
    exact (div_le_one (by positivity : 0 < 1 + t)).mpr (by linarith)
  have hV : (posterior m t x).real {y | v/2 <
      |gaussPotential (postCenter t x) (postScale t) y -
        ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x|} ≤
      2 * Real.exp (-(1/36) * min ((v/2) ^ 2 / (m : ℝ)) (v/2)) := by
    rw [posterior_eq_ballCond ht hm]
    exact gaussPotential_tail_ballCond (postScale_pos ht) hR hm hv2 (postCenter t x)
  have hF : (posterior m t x).real {y | v/2 <
      |referenceEnergy y - ∫ z, referenceEnergy z ∂posterior m t x|} ≤
      2 * Real.exp (-(1/36) * min ((v/2) ^ 2 / (m : ℝ)) (v/2)) := by
    rw [posterior_eq_ballCond ht hm]
    exact referenceEnergy_tail_ballCond (postScale_pos ht) hσ1 hm hv2 (postCenter t x)
  have he : -(1/36 : ℝ) * min ((v/2) ^ 2 / (m : ℝ)) (v/2) ≤
      -(1/144) * min (v ^ 2 / (m : ℝ)) v := by
    have hquad := min_le_left (v ^ 2 / (m : ℝ)) v
    have hlin := min_le_right (v ^ 2 / (m : ℝ)) v
    have hmin : min (v ^ 2 / (m : ℝ)) v / 4 ≤
        min ((v/2) ^ 2 / (m : ℝ)) (v/2) := by
      apply le_min
      · have hid : (v/2) ^ 2 / (m : ℝ) = (v ^ 2 / (m : ℝ)) / 4 := by ring
        rw [hid]
        linarith
      · linarith
    linarith
  calc
    _ ≤ (posterior m t x).real
        ({y | v/2 < |gaussPotential (postCenter t x) (postScale t) y -
          ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x|} ∪
         {y | v/2 < |referenceEnergy y - ∫ z, referenceEnergy z ∂posterior m t x|}) :=
      measureReal_mono (information_tail_subset_energies hm ht x v)
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add hV hF)
    _ = 4 * Real.exp (-(1/36) * min ((v/2) ^ 2 / (m : ℝ)) (v/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)

end
end DiffusionLower.Cloud
