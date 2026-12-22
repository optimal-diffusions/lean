import SqrtDiffusion.Corrector.NovemberExactClippedComparison

/-! Approximate-score clipping leaves exactly the true clipping overflow in
the drift comparison; the approximate score cancels pointwise. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Corrector.November
variable {ι : Type*} [Fintype ι] {h : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def clippingExtraDrift (R : ℝ) (g learned : ℝ → E → E) (t : ℝ) (y : E) : E :=
  clipField R learned t y-clipField R g t y

def clippingPerturbedDrift (R : ℝ) (b g learned : ℝ → E → E) (t : ℝ) (y : E) : E :=
  b t y+g t y+clippingExtraDrift R g learned t y

theorem clippingExtraDrift_bound {R : ℝ} (hR : 0≤R) (g learned : ℝ → E → E)
    (t : ℝ) (y : E) : ‖clippingExtraDrift R g learned t y‖≤2*R := by
  exact (norm_sub_le _ _).trans (by
    have H:=add_le_add (norm_radialClip_le hR (learned t y)) (norm_radialClip_le hR (g t y))
    simpa only [two_mul,clipField] using H)

theorem clippingExtraDrift_exact (R : ℝ) (g : ℝ → E → E) :
    clippingExtraDrift R g g=0 := by funext t y; exact sub_self _

theorem clipping_drift_difference (R : ℝ) (b g learned : ℝ → E → E) (t : ℝ) (y : E) :
    driftPlus b (clipField R learned) t y-clippingPerturbedDrift R b g learned t y=
      clipField R g t y-g t y := by
  unfold driftPlus clippingPerturbedDrift clippingExtraDrift
  abel

theorem clipping_energy_eq_trueOverflow (R : ℝ) (b g learned : ℝ → E → E)
    (w : VectorPath 0 h ι) :
    pathDriftEnergyReal (driftPlus b (clipField R learned)) (clippingPerturbedDrift R b g learned) w=
      exactClippingOverflow 1 R b g w := by
  unfold exactClippingOverflow
  simp only [one_div,inv_one,one_mul]
  unfold pathDriftEnergyReal
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp only [intervalZero,hu,dite_true]
  change ‖driftPlus b (clipField R learned) u (w ⟨u,hu⟩)-clippingPerturbedDrift R b g learned u (w ⟨u,hu⟩)‖^2=
    ‖driftPlus b g u (w ⟨u,hu⟩)-driftPlus b (clipField R g) u (w ⟨u,hu⟩)‖^2
  rw [clipping_drift_difference]
  simp only [driftPlus,add_sub_add_left_eq_sub]
  rw [norm_sub_rev]

end SqrtDiffusion.CurrentUpper
