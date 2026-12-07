import SqrtDiffusion.Simulation.DriftEndpointCorrection
import SqrtDiffusion.Simulation.DriftCoefficientTail
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Genuine local L1 sum of the actual signed endpoint corrections

This constructs a signed L1 function and a genuine a.e. representative. It
asserts neither positivity nor identification with a diffusion endpoint law.
-/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable (d : ℕ) (f : DriftFunction d) {h β : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0:ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d))

/-- The original n-th signed endpoint correction as its true L1 equivalence class. -/
def driftEndpointCorrectionL1 (n : ℕ) : EuclideanSpace ℝ (Fin d) →₁[volume] ℝ :=
  (integrable_driftSignedEndpointCorrection_bound d n f hh hβ hf hf_bound x).1.toL1
    (driftSignedEndpointCorrection d n f h x)

/-- The actual signed L1 sum; summability is proved at the original local scale below. -/
def driftSignedEndpointSeries : EuclideanSpace ℝ (Fin d) →₁[volume] ℝ :=
  ∑' n, driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n

/-- The actual a.e. representative of the constructed L1 sum, with no positive-part operation. -/
def driftSignedEndpointDensity (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  driftSignedEndpointSeries d f hh hβ hf hf_bound x y

/-- Every actual coefficient's L1 norm has the source majorant. -/
theorem norm_driftEndpointCorrectionL1_le (n : ℕ) :
    ‖driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n‖ ≤ driftMomentCoefficient n h β 2 := by
  have hi := integrable_driftSignedEndpointCorrection_bound d n f hh hβ hf hf_bound x
  change ‖hi.1.toL1 _‖ ≤ _
  rw [Integrable.norm_toL1_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hi.1.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs] using hi.2

/-- Genuine norm-summability follows from the actual local coefficient bound. -/
theorem summable_norm_driftEndpointCorrectionL1 (hsmall : β^2*h*2 ≤ 1/128) :
    Summable (fun n => ‖driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_driftEndpointCorrectionL1_le d f hh hβ hf hf_bound x)
    (summable_driftMomentCoefficient hh hβ (by norm_num) hsmall)

/-- This is genuine integrability of the L1 representative, not a formal pointwise series. -/
theorem integrable_driftSignedEndpointDensity :
    Integrable (driftSignedEndpointDensity d f hh hβ hf hf_bound x) volume :=
  L1.integrable_coeFn _

/-- Every finite order retains its actual endpoint representative almost everywhere. -/
theorem driftEndpointCorrectionL1_ae (n : ℕ) :
    (driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n : _ → ℝ) =ᵐ[volume]
      driftSignedEndpointCorrection d n f h x :=
  Integrable.coeFn_toL1 _

/-- The constructed L1 representative is the literal series almost everywhere. -/
theorem driftSignedEndpointDensity_ae_tsum (hsmall : β^2*h*2 ≤ 1/128) :
    driftSignedEndpointDensity d f hh hβ hf hf_bound x =ᵐ[volume]
      (fun y => ∑' n, driftSignedEndpointCorrection d n f h x y) := by
  have hn := summable_norm_driftEndpointCorrectionL1 d f hh hβ hf hf_bound x hsmall
  have ht := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hn)
  have ha := ae_all_iff.mpr (driftEndpointCorrectionL1_ae d f hh hβ hf hf_bound x)
  filter_upwards [ht,ha] with y hy ha
  exact hy.trans (tsum_congr (fun n => ha n))

/-- The original finite partial signed density includes exactly orders zero through m. -/
def driftSignedEndpointPartial (m : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n ∈ Finset.range (m+1), driftSignedEndpointCorrection d n f h x y

/-- Finite L1 sums represent precisely the actual finite signed heat corrections. -/
theorem driftEndpointCorrectionL1_partial_ae (m : ℕ) :
    (∑ n ∈ Finset.range (m+1), driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n :
      EuclideanSpace ℝ (Fin d) →₁[volume] ℝ) =ᵐ[volume] driftSignedEndpointPartial d f (h := h) x m := by
  have hs := Lp.coeFn_fun_finsetSum (Finset.range (m+1))
    (driftEndpointCorrectionL1 d f hh hβ hf hf_bound x)
  have ha := ae_all_iff.mpr (driftEndpointCorrectionL1_ae d f hh hβ hf hf_bound x)
  filter_upwards [hs,ha] with y hy ha
  exact hy.trans (Finset.sum_congr rfl (fun n _ => ha n))

/-- The literal omitted orders begin at m+1, including m=0. -/
theorem norm_driftSignedEndpointSeries_sub_partial_le
    (hsmall : β^2*h*2 ≤ 1/128) (m : ℕ) :
    ‖driftSignedEndpointSeries d f hh hβ hf hf_bound x -
      ∑ n ∈ Finset.range (m+1), driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n‖ ≤ (1/2:ℝ)^m := by
  let F := driftEndpointCorrectionL1 d f hh hβ hf hf_bound x
  have hn := summable_norm_driftEndpointCorrectionL1 d f hh hβ hf hf_bound x hsmall
  have hs : Summable F := hn.of_norm
  have ht : Summable (fun n => ‖F (n+(m+1))‖) := (summable_nat_add_iff (m+1)).mpr hn
  have hc := (summable_nat_add_iff (f := fun n => driftMomentCoefficient n h β 2) (m+1)).mpr
    (summable_driftMomentCoefficient hh hβ (by norm_num) hsmall)
  change ‖(∑' n, F n) - ∑ n ∈ Finset.range (m+1), F n‖ ≤ _
  rw [← hs.sum_add_tsum_nat_add (m+1),add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum
    (fun n => norm_driftEndpointCorrectionL1_le d f hh hβ hf hf_bound x (n+(m+1))) hc).trans
      (tsum_driftMomentCoefficient_tail_le_half_pow hh hβ (by norm_num) hsmall m))

/-- Quantitative L1 convergence holds for the true endpoint representatives. -/
theorem integral_abs_driftSignedEndpointDensity_sub_partial_le
    (hsmall : β^2*h*2 ≤ 1/128) (m : ℕ) :
    Integrable (fun y => driftSignedEndpointDensity d f hh hβ hf hf_bound x y -
      driftSignedEndpointPartial d f (h := h) x m y) volume ∧
    (∫ y, |driftSignedEndpointDensity d f hh hβ hf hf_bound x y -
      driftSignedEndpointPartial d f (h := h) x m y|) ≤ (1/2:ℝ)^m := by
  let S := driftSignedEndpointSeries d f hh hβ hf hf_bound x
  let P := ∑ n ∈ Finset.range (m+1), driftEndpointCorrectionL1 d f hh hβ hf hf_bound x n
  have he : (S-P : EuclideanSpace ℝ (Fin d) →₁[volume] ℝ) =ᵐ[volume]
      (fun y => driftSignedEndpointDensity d f hh hβ hf hf_bound x y - driftSignedEndpointPartial d f (h := h) x m y) := by
    filter_upwards [Lp.coeFn_sub S P,driftEndpointCorrectionL1_partial_ae d f hh hβ hf hf_bound x m] with y hy hp
    exact hy.trans (congrArg (fun z => S y-z) hp)
  refine ⟨(L1.integrable_coeFn (S-P)).congr he, ?_⟩
  calc
    _ = ∫ y, ‖(S-P) y‖ := by
      apply integral_congr_ae
      filter_upwards [he] with y hy
      simp only [hy,Real.norm_eq_abs]
    _ = ‖S-P‖ := by
      rw [L1.norm_def,integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable (S-P))]
    _ ≤ _ := norm_driftSignedEndpointSeries_sub_partial_le d f hh hβ hf hf_bound x hsmall m

end SqrtDiffusion.Simulation
