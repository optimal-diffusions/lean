import SqrtDiffusion.Algorithm.IntervalACTargetLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The deterministic damped guide of a bounded measurable force is genuinely
absolutely continuous, with the original drift identity almost everywhere. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Algorithm
open SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal

/-- A globally bounded integrable vector field has a globally Lipschitz primitive. -/
theorem bounded_primitive_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℝ → V) (hi : Integrable L volume) (M : ℝ) (hM : 0≤M) (hb : ∀ u,‖L u‖≤M) :
    LipschitzWith ⟨M,hM⟩ (fun t => ∫ u in (0:ℝ)..t,L u) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm,intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable,
    Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hb u)

/-- The integrating-factor force, extended by zero outside the actual panel. -/
def parametrixWeightedForce {d : ℕ} (eta H : ℝ) (F : ℝ → E d) : ℝ → E d :=
  (Icc 0 H).indicator (fun u => Real.exp (eta*u) • F u)

/-- The deterministic mean of the reference process. -/
def parametrixGuide {d : ℕ} (eta H : ℝ) (x : E d) (F : ℝ → E d) (t : ℝ) : E d :=
  Real.exp (-eta*t) • (x+∫ u in (0:ℝ)..t,parametrixWeightedForce eta H F u)

@[simp] theorem parametrixGuide_zero {d : ℕ} (eta H : ℝ) (x : E d) (F : ℝ → E d) :
    parametrixGuide eta H x F 0=x := by simp [parametrixGuide]

theorem parametrixWeightedForce_bound {d : ℕ} {eta H C : ℝ} (heta : 0≤eta) (hC : 0≤C)
    (F : ℝ → E d) (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) (u : ℝ) :
    ‖parametrixWeightedForce eta H F u‖≤Real.exp (eta*H)*C := by
  by_cases hu : u∈Icc (0:ℝ) H
  · rw [parametrixWeightedForce,indicator_of_mem hu,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((Real.exp_le_exp).2 (mul_le_mul_of_nonneg_left hu.2 heta)) (hb u hu)
      (norm_nonneg _) (Real.exp_pos _).le
  · rw [parametrixWeightedForce,indicator_of_notMem hu,norm_zero]
    positivity

theorem integrable_parametrixWeightedForce {d : ℕ} {eta H C : ℝ}
    (heta : 0≤eta) (hC : 0≤C) (F : ℝ → E d) (hm : Measurable F)
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) :
    Integrable (parametrixWeightedForce eta H F) volume := by
  have hwm : Measurable (fun u => Real.exp (eta*u) • F u) :=
    ((measurable_const.mul measurable_id).exp).smul hm
  have hi : IntegrableOn (fun u => Real.exp (eta*u) • F u) (Icc 0 H) volume := by
    apply Integrable.of_bound hwm.aestronglyMeasurable (Real.exp (eta*H)*C)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simpa only [parametrixWeightedForce,indicator_of_mem hu] using
      parametrixWeightedForce_bound heta hC F hb u
  exact (integrable_indicator_iff measurableSet_Icc).2 hi

theorem parametrixGuide_continuous {d : ℕ} {eta H C : ℝ}
    (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d) (hm : Measurable F)
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) : Continuous (parametrixGuide eta H x F) := by
  have hi := integrable_parametrixWeightedForce heta hC F hm hb
  exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-eta*t))).smul
    (continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0))

theorem parametrixGuide_absolutelyContinuous {d : ℕ} {eta H C : ℝ}
    (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d) (hm : Measurable F)
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) :
    AbsolutelyContinuousOnInterval (parametrixGuide eta H x F) 0 H := by
  have hi := integrable_parametrixWeightedForce heta hC F hm hb
  have hp := bounded_primitive_lipschitz _ hi (Real.exp (eta*H)*C) (by positivity)
    (parametrixWeightedForce_bound heta hC F hb)
  have hpc := hp.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := H)
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-eta*t)) := by fun_prop
  exact he.contDiffOn.absolutelyContinuousOnInterval.smul
    ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => x)).contDiffOn.absolutelyContinuousOnInterval.add hpc)

/-- The original force is recovered at almost every actual panel time. -/
theorem parametrixGuide_ae_derivative {d : ℕ} {eta H C : ℝ}
    (heta : 0≤eta) (hC : 0≤C) (x : E d) (F : ℝ → E d) (hm : Measurable F)
    (hb : ∀ u∈Icc (0:ℝ) H,‖F u‖≤C) :
    ∀ᵐ t : ℝ,t∈Icc (0:ℝ) H → HasDerivAt (parametrixGuide eta H x F)
      (F t-eta • parametrixGuide eta H x F t) t := by
  have hi := integrable_parametrixWeightedForce heta hC F hm hb
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with t ht htI
  have he := ((hasDerivAt_id t).const_mul (-eta)).exp
  have hprod := he.smul ((ht 0).const_add x)
  convert hprod using 1
  · rfl
  · rw [parametrixWeightedForce,indicator_of_mem htI]
    dsimp only [parametrixGuide,id_eq]
    have hc : Real.exp (-eta*t)*Real.exp (eta*t)=1 := by
      rw [← Real.exp_add,show -eta*t+eta*t=0 by ring,Real.exp_zero]
    simp only [smul_smul,hc,one_smul]
    change F t-(eta*Real.exp (-eta*t)) • (x+∫ u in (0:ℝ)..t,parametrixWeightedForce eta H F u)=
      F t+(Real.exp (-eta*t)*(-eta*1)) • (x+∫ u in (0:ℝ)..t,parametrixWeightedForce eta H F u)
    module

end SqrtDiffusion.CurrentUpper
