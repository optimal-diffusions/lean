import DiffusionLower.Revision20261203.CompactGaussianEventMass
import DiffusionLower.Reduction.ConditionalHellinger
import SqrtDiffusion.Probability.TotalVariation

/-!
# Actual common-output losses for the compact Gaussian pair

These statements connect the concrete terminal probability laws to the
repository's existing TV and unhalved Hellinger definitions. No posterior
event estimates or divergence-transport promises remain as hypotheses.
-/

open MeasureTheory Set SqrtDiffusion

namespace DiffusionLower.Revision20261203

private theorem compact_receiver_radius_pos {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1/4) :
    0 < 4 * Real.sqrt (Real.log (1/β)) :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr
    (Real.log_pos ((lt_div_iff₀ hβ).2 (by linarith))))

/-- Common output under Hellinger accuracy on the two actual compact
targets. The conclusion is the necessary relation h²β ≲ ε² used in
Lemma 5.2. The probability instances are built from explicit normalization. -/
theorem compact_actual_common_hellinger {β B b h ε : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1/4) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hrB : 4 * Real.sqrt (Real.log (1/β)) < B)
    (hMass : b*Real.log (B / (4 * Real.sqrt (Real.log (1/β)))) = β) :
    let r := 4 * Real.sqrt (Real.log (1/β))
    let P := compactBaseLaw r B b β
    let Ph := compactChangedLaw r B b β h
    let hProb := compact_pair_probability (compact_receiver_radius_pos hβ hβ1)
      hrB.le hb hMass hβ.le (show β < 1 by linarith) hh
    @squaredHellinger ℝ _ P Q hProb.1 inferInstance ≤ ε^2 →
      @squaredHellinger ℝ _ Ph Q hProb.2 inferInstance ≤ ε^2 →
        h^2 * β ≤ 432 * ε^2 := by
  intro r P Ph hProb hP hPh
  let E := Ici (r/2)
  obtain ⟨hp0, hq, hgap⟩ := compact_actual_event_separation hβ hβ1 hh hh1 hb hrB hMass
  have hP1 := (@DiffusionLower.ConditionalHellinger.event_root_gap_le ℝ _ P Q
    hProb.1 inferInstance E measurableSet_Ici).trans hP
  have hP2 := (@DiffusionLower.ConditionalHellinger.event_root_gap_le ℝ _ Ph Q
    hProb.2 inferInstance E measurableSet_Ici).trans hPh
  rw [← sq_abs] at hP1 hP2
  exact hellinger_common_output_from_event hβ hh hp0 hq hgap
    ((sq_le_sq₀ (abs_nonneg _) hε).1 hP1)
    ((sq_le_sq₀ (abs_nonneg _) hε).1 hP2)

/-- Common output under TV accuracy on the two actual compact targets. -/
theorem compact_actual_common_tv {β B b h ε : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1/4) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hb : 0 ≤ b) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hrB : 4 * Real.sqrt (Real.log (1/β)) < B)
    (hMass : b*Real.log (B / (4 * Real.sqrt (Real.log (1/β)))) = β) :
    let r := 4 * Real.sqrt (Real.log (1/β))
    let P := compactBaseLaw r B b β
    let Ph := compactChangedLaw r B b β h
    let hProb := compact_pair_probability (compact_receiver_radius_pos hβ hβ1)
      hrB.le hb hMass hβ.le (show β < 1 by linarith) hh
    @totalVariationDistance ℝ _ P Q hProb.1 inferInstance ≤ ε →
      @totalVariationDistance ℝ _ Ph Q hProb.2 inferInstance ≤ ε →
        h * β ≤ 6 * ε := by
  intro r P Ph hProb hP hPh
  let E := Ici (r/2)
  obtain ⟨_, _, hgap⟩ := compact_actual_event_separation hβ hβ1 hh hh1 hb hrB hMass
  have hP1 := (@abs_measureReal_sub_le_totalVariationDistance ℝ _ P Q hProb.1 inferInstance
    E measurableSet_Ici).trans hP
  have hP2 := (@abs_measureReal_sub_le_totalVariationDistance ℝ _ Ph Q hProb.2 inferInstance
    E measurableSet_Ici).trans hPh
  exact tv_common_output_from_event hgap hP1 hP2

end DiffusionLower.Revision20261203
