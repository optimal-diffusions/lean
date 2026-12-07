import SqrtDiffusion.Algorithm.NovemberGridGaussianSelector
import SqrtDiffusion.Tests.CovarianceProbe
import SqrtDiffusion.Tests.RootMeanSquareGeometry
import Mathlib.Tactic.Abel

/-! Algebraic receiver for the learned one-sided probes. The cache error is
not canceled as it is in an older paired-probe test. -/

open MeasureTheory ProbabilityTheory SqrtDiffusion.Diffusion
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

open SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def normalizedLearned (oracle : ℝ × E → E) (s a : ℝ) (z g : E) : E :=
  (Real.sqrt a)⁻¹ • (probe oracle s a z (oracle (s,z)) g - oracle (s,z))

def idealProbe (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (z g : E) : E :=
  Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior s z) g

def shiftedLearnedError (prior : Measure E) [IsFiniteMeasure prior] (oracle : ℝ × E → E)
    (s a : ℝ) (z g : E) : E :=
  let b := Oracle.queryScale a
  let y := Oracle.estimateQuery a z (oracle (s,z)) g
  (Real.sqrt a)⁻¹ • (b⁻¹ •
    (oracle (s + Real.log b,y) - Channel.posteriorMean prior (s + Real.log b) y))

def normalizedCacheError (prior : Measure E) [IsFiniteMeasure prior] (oracle : ℝ × E → E)
    (s a : ℝ) (z : E) : E :=
  (Real.sqrt a)⁻¹ • (oracle (s,z) - Channel.posteriorMean prior s z)

theorem normalizedLearned_eq (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s a : ℝ) (z g : E) :
    normalizedLearned oracle s a z g =
      idealProbe prior s z g +
      normalizedCovarianceProbeError prior s a z (oracle (s,z)) g +
      shiftedLearnedError prior oracle s a z g - normalizedCacheError prior oracle s a z := by
  unfold normalizedLearned idealProbe normalizedCovarianceProbeError
    shiftedLearnedError normalizedCacheError Oracle.exactEstimateAtAnchor
    probe Oracle.estimateQuery Oracle.queryScale
  dsimp only
  simp only [smul_sub]
  abel

theorem estimate_eq_rms {q : ℕ} (oracle : ℝ × E → E) (s a : ℝ) (z : E)
    (ha : 0 < a) (bank : Fin q → E) :
    estimate oracle s a z bank =
      rootMeanSquare q (fun j (u : Fin q → E) => normalizedLearned oracle s a z (u j)) bank := by
  unfold estimate rootMeanSquare normalizedLearned
  dsimp only
  congr 1
  have hnonneg : 0 ≤ (Real.sqrt a)⁻¹ := by positivity
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, mul_pow, inv_pow, Real.sq_sqrt ha.le]
  rw [← Finset.mul_sum]
  ring

private theorem rms_add_le (q : ℕ) (f g : Fin q → E) :
    rootMeanSquare q (fun j (_ : Unit) => f j + g j) () ≤
      rootMeanSquare q (fun j (_ : Unit) => f j) () +
      rootMeanSquare q (fun j (_ : Unit) => g j) () := by
  simpa only [add_sub_cancel_left] using
    rootMeanSquare_le_add_difference q
      (fun j (_ : Unit) => f j + g j) (fun j (_ : Unit) => f j) ()

private theorem rms_abs_diff_le (q : ℕ) (f g : Fin q → E) :
    |rootMeanSquare q (fun j (_ : Unit) => f j) () -
      rootMeanSquare q (fun j (_ : Unit) => g j) ()| ≤
        rootMeanSquare q (fun j (_ : Unit) => f j - g j) () := by
  rw [abs_le]
  have h₁ := rootMeanSquare_le_add_difference q
    (fun j (_ : Unit) => f j) (fun j (_ : Unit) => g j) ()
  have h₂ := rootMeanSquare_le_add_difference q
    (fun j (_ : Unit) => g j) (fun j (_ : Unit) => f j) ()
  have he : rootMeanSquare q (fun j (_ : Unit) => g j - f j) () =
      rootMeanSquare q (fun j (_ : Unit) => f j - g j) () := by
    unfold rootMeanSquare
    simp only [norm_sub_rev (g _) (f _)]
  rw [he] at h₂
  constructor <;> linarith

/-- Pointwise learned-bank estimate: the ideal deviation, one-sided analytic
error, shifted score RMS and uncanceled cache error are separate budgets. -/
theorem estimate_abs_error_le {q : ℕ} (hq : 0 < q) (prior : Measure E)
    [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    (s a : ℝ) (ha : 0 < a) (z : E) (bank : Fin q → E) (F₀ : ℝ) :
    |estimate oracle s a z bank - F₀| ≤
      |rootMeanSquare q (fun j (_ : Unit) => idealProbe prior s z (bank j)) () - F₀| +
      rootMeanSquare q (fun j (_ : Unit) =>
        normalizedCovarianceProbeError prior s a z (oracle (s,z)) (bank j)) () +
      rootMeanSquare q (fun j (_ : Unit) => shiftedLearnedError prior oracle s a z (bank j)) () +
      ‖normalizedCacheError prior oracle s a z‖ := by
  let L : Fin q → E := fun j => normalizedLearned oracle s a z (bank j)
  let I : Fin q → E := fun j => idealProbe prior s z (bank j)
  let R : Fin q → E := fun j =>
    normalizedCovarianceProbeError prior s a z (oracle (s,z)) (bank j)
  let S : Fin q → E := fun j => shiftedLearnedError prior oracle s a z (bank j)
  let B : E := normalizedCacheError prior oracle s a z
  let M : (Fin q → E) → ℝ := fun f => rootMeanSquare q (fun j (_ : Unit) => f j) ()
  have hF : estimate oracle s a z bank = M L := estimate_eq_rms oracle s a z ha bank
  have he (j : Fin q) : L j - I j = (R j + S j) + (-B) := by
    rw [show L j = I j + R j + S j - B from normalizedLearned_eq prior oracle s a z (bank j)]
    abel
  have hsep : |M L - M I| ≤ M R + M S + ‖B‖ := by
    have ht : |M L - M I| ≤ M (fun j => L j - I j) := rms_abs_diff_le q L I
    have hfun : (fun j => L j - I j) = fun j => (R j + S j) + (-B) := funext he
    rw [hfun] at ht
    have houter : M (fun j => (R j + S j) + (-B)) ≤ M (fun j => R j + S j) + M (fun _ => -B) :=
      rms_add_le q (fun j => R j + S j) (fun _ => -B)
    have hinner : M (fun j => R j + S j) ≤ M R + M S := rms_add_le q R S
    have hcache : M (fun _ => -B) ≤ ‖B‖ := by
      apply rootMeanSquare_le_of_node_bounds q hq _ () _ (norm_nonneg _)
      intro _
      simp
    linarith
  have htriangle : |M L - F₀| ≤ |M L - M I| + |M I - F₀| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (M L - M I) (M I - F₀)
  change |estimate oracle s a z bank - F₀| ≤ |M I - F₀| + M R + M S + ‖B‖
  rw [hF]
  linarith

open SqrtDiffusion.Algorithm.UniformDyadicSelector in
/-- A successful one-sided bank supplies the exact two deterministic
covariance comparisons at the level actually selected on the revised grid. -/
theorem selectAt_covariance_on_budget {N J i q : ℕ} (hi : i < N) (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    {hf σa σh s : ℝ} (hhf : 0 < hf) (hσa : 0 < σa) (hσh : 0 < σh)
    (hc : capacity J i hi ≠ 0) (z : E) (bank : Fin q → E) (F₀ : ℝ)
    (hbudget :
      let H := step hf (capacity J i hi)
      let a := σa * H
      let T := σh / (8*H)
      |rootMeanSquare q (fun j (_ : Unit) => idealProbe prior s z (bank j)) () - F₀| ≤ F₀/8 ∧
      rootMeanSquare q (fun j (_ : Unit) =>
        normalizedCovarianceProbeError prior s a z (oracle (s,z)) (bank j)) () ≤ F₀/8 + T/3 ∧
      rootMeanSquare q (fun j (_ : Unit) => shiftedLearnedError prior oracle s a z (bank j)) () ≤ T/3 ∧
      ‖normalizedCacheError prior oracle s a z‖ ≤ T/3) :
    let j := (selectAt (J := J) hi hf σa σh s oracle z bank).val
    (0 < j → F₀ ≤ (3/2:ℝ)*σh/step hf j ∧ F₀ < 4*σh/step hf j) ∧
    (j < capacity J i hi → σh/(4*step hf j) < F₀) := by
  let H := step hf (capacity J i hi)
  let a := σa * H
  let T := σh / (8*H)
  let F := estimate oracle s a z bank
  have ha : 0 < a := mul_pos hσa (step_pos hhf _)
  have herr := estimate_abs_error_le hq prior oracle s a ha z bank F₀
  obtain ⟨hI,hR,hS,hB⟩ := hbudget
  change _ ≤ F₀/8 + T/3 at hR
  change _ ≤ T/3 at hS hB
  have hgood : |F - F₀| ≤ F₀/4 + T := by
    change |F - F₀| ≤ _ at herr
    linarith
  have h := abs_le.mp hgood
  have hlo : (3/4:ℝ)*F₀ - T ≤ F := by linarith [h.1]
  have hup : F ≤ (5/4:ℝ)*F₀ + T := by linarith [h.2]
  dsimp only
  simp only [selectAt, ite_eq_right hc]
  exact covariance_bounds hi hhf hσh hlo hup

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
