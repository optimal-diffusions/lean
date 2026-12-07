import SqrtDiffusion.Channel.GaussianLinearMGF
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def windowExp (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp x)

theorem windowExp_add (a b : ℝ) : windowExp (a+b)=windowExp a * windowExp b := by
  rw [windowExp,exp_add,ENNReal.ofReal_mul (exp_pos _).le];rfl

/-- Exact finite-dimensional Gaussian innovation density with its sign fixed
for the perturbed law relative to the reference. -/
theorem window_shiftedGaussian (v : E) :
    (stdGaussian E).map (fun g => g+v) =
    (stdGaussian E).withDensity (fun g => windowExp (inner ℝ v g-‖v‖^2/2)) := by
  let e := MeasurableEquiv.addRight v
  let f := fun g : E => ENNReal.ofReal (((sqrt (2*Real.pi))⁻¹)^Fintype.card ι * exp (-‖g‖^2/2))
  let L := fun g : E => windowExp (inner ℝ v g-‖v‖^2/2)
  have mf : Measurable f := by dsimp [f];fun_prop
  have mL : Measurable L := by dsimp [L,windowExp];fun_prop
  rw [stdGaussian_eq_withDensity]
  change ((volume : Measure E).withDensity f).map e=((volume : Measure E).withDensity f).withDensity L
  rw [map_withDensity_equiv _ e f mf,show (volume : Measure E).map e=volume from Measure.IsAddRightInvariant.map_add_right_eq_self v,
    ←withDensity_mul volume mf mL]
  congr 1
  funext g
  change ENNReal.ofReal (_*exp (-‖g-v‖^2/2))=f g*L g
  dsimp only [f,L,windowExp]
  rw [←ENNReal.ofReal_mul (by positivity),mul_assoc,←exp_add, norm_sub_sq_real,real_inner_comm g v]
  congr 3
  ring

theorem window_shiftedGaussian_test (v : E) (φ : E → ℝ≥0∞) (mφ : Measurable φ) :
    (∫⁻ g,φ (g+v) ∂stdGaussian E) =
    ∫⁻ g,windowExp (inner ℝ v g-‖v‖^2/2)*φ g ∂stdGaussian E := by
  rw [←lintegral_map mφ (by fun_prop : Measurable (fun g : E => g+v)),window_shiftedGaussian,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold windowExp;fun_prop) mφ]
  rfl

/-- Under the shifted law the increment in log likelihood has mean +‖v‖²/2. -/
theorem window_shiftedGaussian_mgf (v : E) (q : ℝ) :
    (∫⁻ g,windowExp (q*(inner ℝ v (g+v)-‖v‖^2/2)) ∂stdGaussian E)=
      windowExp ((q^2+q)*‖v‖^2/2) := by
  have eq (g : E) : q*(inner ℝ v (g+v)-‖v‖^2/2)=q*inner ℝ v g+q*‖v‖^2/2 := by
    rw [inner_add_right,real_inner_self_eq_norm_sq];ring
  simp_rw [eq,windowExp_add]
  rw [lintegral_mul_const _ (by unfold windowExp;fun_prop)]
  have mg := ofReal_integral_eq_lintegral_ofReal (integrable_stdGaussian_exp_inner v q)
    (ae_of_all _ fun _ => (exp_pos _).le)
  rw [integral_stdGaussian_exp_inner] at mg
  change (∫⁻ g,ENNReal.ofReal (exp (q*inner ℝ v g)) ∂stdGaussian E)*_ = _
  rw [←mg]
  change windowExp (q^2*‖v‖^2/2)*_=_
  rw [←windowExp_add];congr 1;ring

end SqrtDiffusion.November
