import DiffusionLower.SquareRoot.Input
import DiffusionLower.Reduction.ReferenceKL

/-! # Reference transfer for the actual ambient cloud family

The private helper isolates only the reference-reduction algebra. Its
visibility premise is discharged by the actual Window theorem in the final
source-facing join; no such premise belongs to the final sampling theorem.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace DiffusionLower.SquareRoot
noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Actual admissible inputs and actual events instantiate the arbitrary-seed
reference reduction. The only quantitative supplier is the literal local R
probability, supplied by the proved Window construction downstream. -/
theorem count_lower_bound_of_local_visibility
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc w epsTV : ℝ}
    (hD : Dense.dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : 0 < w) (hesc : 0 < esc)
    (hvisible : ∀ q : Query (Dense.localDimension D),
      hiddenLaw (Dense.localDimension D) w {h | q ∈ hiddenRevealingSet h Dense.terminalVariance esc} ≤
        ENNReal.ofReal (2/(sizeCount (Dense.localDimension D) w : ℝ)))
    (hterm : TerminatesAS A μ D δ esc) (hTV : uniformTV A μ D δ esc ≤ epsTV)
    (hepsTV : epsTV ≤ 1/8) :
    ENNReal.ofReal ((sizeCount (Dense.localDimension D) w : ℝ)/8) ≤
      uniformCount A μ D δ esc := by
  have hm := Dense.localDimension_pos_of_threshold hD
  have hmd := Dense.localDimension_le_ambient_of_threshold hD hDd
  have hk : (0 : ℝ) < sizeCount (Dense.localDimension D) w :=
    by exact_mod_cast sizeCount_pos (Dense.localDimension D) w
  have hrem := (Dense.dimensionThreshold_spec hD).2.2
  have := isProbabilityMeasure_hiddenLaw hm w
  let I : Hidden (Dense.localDimension D) w → Input d D δ esc :=
    cloudInput hD hDd hδ hδ1 hw.le hesc
  let J : Input d D δ esc := Dense.referenceInput hD hDd hδ hδ1
  have hhidden : Measurable (fun p : Hidden (Dense.localDimension D) w × Query d =>
      (I p.1).oracle p.2) := measurable_ambientField hmd hm w δ esc
  have hag : ∀ h : Hidden (Dense.localDimension D) w, ∀ q ∉ ambientRevealingSet hmd δ esc h,
      (I h).oracle q = J.oracle q := fun h q hq => ambientField_agree hmd hesc h q hq
  have hmass : ∀ h : Hidden (Dense.localDimension D) w, 3/4 ≤ (I h).target.real
      (ambientPrivateSet hmd δ h) := by
    intro h
    exact (by linarith : (3 : ℝ)/4 ≤ 1-Dense.remainder D).trans
      (cloudInput_target_private_mass hD hDd hδ hδ1 hw.le hesc h)
  apply le_of_lt
  apply lt_of_not_ge
  intro hcount
  have hsmall : ENNReal.ofReal (2/(sizeCount (Dense.localDimension D) w : ℝ)) *
      A.expectedCount J.oracle μ + ENNReal.ofReal (Dense.remainder D) ≤
        ENNReal.ofReal (1/2) := by
    calc
      _ ≤ ENNReal.ofReal (2/(sizeCount (Dense.localDimension D) w : ℝ)) *
          ENNReal.ofReal ((sizeCount (Dense.localDimension D) w : ℝ)/8) +
            ENNReal.ofReal (Dense.remainder D) := by
        gcongr
        exact (expectedCount_le_uniformCount A μ D δ esc J).trans hcount
      _ = ENNReal.ofReal (1/4+Dense.remainder D) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2/(sizeCount (Dense.localDimension D) w : ℝ)),
          ← ENNReal.ofReal_add (by positivity) (Dense.remainder_pos D).le]
        congr 1
        field_simp
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨h, hsep⟩ := A.reference_tv J.measurable_oracle hhidden
    (measurableSet_joint_ambientRevealingSet hmd hm w δ esc)
    (measurableSet_joint_ambientPrivateSet hmd w δ) hag
    (fun q => (ambientRevealingSet_prob_le hmd q).trans (hvisible _))
    (ambientPrivateSet_prob_le hD hDd hw) (hterm J)
    (fun h => (I h).target) (by norm_num : (0 : ℝ) ≤ 1/2) hmass hsmall
  have hsep' : (1 : ℝ)/4 ≤ uniformTV A μ D δ esc := by
    have htv := tv_le_uniformTV A μ D δ esc (I h)
    change (3 : ℝ)/4-1/2 ≤ SqrtDiffusion.totalVariationDistance
      (I h).target (outputLaw A μ (I h)) at hsep
    linarith
  linarith

end
end DiffusionLower.SquareRoot
