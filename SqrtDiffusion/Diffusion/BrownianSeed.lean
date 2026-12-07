import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Positivity

/-! # The genuine countable Gaussian seed and its fourth-moment tail

Both the complete finite seed tuple and the real fourth moment are obtained
from the actual product measure. No random-process law is a premise.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev Seed := ℕ → ℝ

def seedMeasure : Measure Seed := Measure.infinitePi (fun _ => gaussianReal 0 1)

instance : IsProbabilityMeasure seedMeasure := by unfold seedMeasure; infer_instance

theorem seed_eval_map (n : ℕ) :
    seedMeasure.map (fun ω => ω n) = gaussianReal 0 1 := by
  exact Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) n

theorem seed_eval_measurePreserving (n : ℕ) :
    MeasurePreserving (fun ω : Seed => ω n) seedMeasure (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n

def seedPrefix (N : ℕ) (ω : Seed) : Fin N → ℝ := fun i => ω i

theorem seedPrefix_map (N : ℕ) :
    seedMeasure.map (seedPrefix N) = Measure.pi (fun _ : Fin N => gaussianReal 0 1) := by
  change (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).map
    (fun ω (i : Fin N) => ω i.val) = _
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => gaussianReal 0 1) (f := fun i : Fin N => i.val) Fin.val_injective)

theorem seed_independent : iIndepFun (fun n (ω : Seed) => ω n) seedMeasure :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

theorem seed_eval_memLp (n : ℕ) (p : ℝ≥0) :
    MemLp (fun ω : Seed => ω n) p seedMeasure := by
  simpa only [Function.comp_def,id_eq] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) p).comp_measurePreserving
      (seed_eval_measurePreserving n)

def fourthMoment : ℝ := ∫ x : ℝ, |x|^4 ∂gaussianReal 0 1

theorem fourthMoment_integrable : Integrable (fun x : ℝ => |x|^4) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (4:ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal 4
  simpa only [id_eq,Real.norm_eq_abs] using h.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)

theorem fourthMoment_nonneg : 0 ≤ fourthMoment :=
  integral_nonneg (fun _ => by positivity)

theorem seed_fourthMoment_integrable (n : ℕ) :
    Integrable (fun ω : Seed => |ω n|^4) seedMeasure := by
  have h : MemLp (fun ω : Seed => ω n) (4:ℝ≥0∞) seedMeasure := seed_eval_memLp n 4
  simpa only [Real.norm_eq_abs] using h.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)

theorem seed_fourthMoment (n : ℕ) :
    (∫ ω : Seed, |ω n|^4 ∂seedMeasure) = fourthMoment := by
  unfold fourthMoment
  rw [← seed_eval_map n,integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)]

theorem seed_tail_bound_real (n : ℕ) {r : ℝ} (hr : 0 < r) :
    seedMeasure.real {ω : Seed | r < |ω n|} ≤ fourthMoment / r^4 := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := seedMeasure) (f := fun ω : Seed => |ω n|^4)
    (ae_of_all _ fun _ => by positivity) (seed_fourthMoment_integrable n) (r^4)
  rw [seed_fourthMoment] at h
  have hm : seedMeasure.real {ω : Seed | r < |ω n|} ≤
      seedMeasure.real {ω : Seed | r^4 ≤ |ω n|^4} := by
    apply measureReal_mono (h₂ := measure_ne_top seedMeasure _)
    intro ω hω
    exact pow_le_pow_left₀ hr.le hω.le _
  apply (le_div_iff₀ (pow_pos hr 4)).mpr
  simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hm (pow_nonneg hr.le 4)).trans h

theorem seed_tail_bound (n : ℕ) {r : ℝ} (hr : 0 < r) :
    seedMeasure {ω : Seed | r < |ω n|} ≤ ENNReal.ofReal (fourthMoment / r^4) := by
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_nonneg fourthMoment_nonneg (pow_nonneg hr.le 4))]
  exact seed_tail_bound_real n hr

end SqrtDiffusion.Diffusion.Brownian
