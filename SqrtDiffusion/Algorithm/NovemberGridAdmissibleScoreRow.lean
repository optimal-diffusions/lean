import SqrtDiffusion.Algorithm.NovemberGridScoreHellinger

/-! Convert an actual admissible pre-transition record into exactly the physical
`(s,z,h)` and untagged pair of measures used by the one-step theorem. No assumption
that an overshoot or a padded dummy level has the nominal, untruncated length. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {ι A : Type u} [Fintype ι] [MeasurableSpace A] {N J : ℕ}
local notation "V" => EuclideanSpace ℝ ι

def gridPhysicalStep {N J : ℕ} (a b : ℝ) (j : Level J) := physicalLength ((b-a)/(N:ℝ)) j

theorem gridPhysicalStep_nonneg {a b : ℝ} (hab : a ≤ b) (j : Level J) :
    0 ≤ gridPhysicalStep (N := N) a b j := by
  unfold gridPhysicalStep physicalLength
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _))

omit [MeasurableSpace A] in
theorem observedRowScore_admissible {Z : Type u} [MeasurableSpace Z]
    (Tr : ℝ → Kernel (ℝ × Z) Z) (φ : ℝ × Z → ℝ≥0∞) (a b : ℝ) (i : ℕ) (p : Observed N J Z A i)
    (had : admissible (liftedInput i p).1.1 p.2.1) :
    observedRowScore Tr φ (uniformClock a b) i p =
    rowScore Tr φ (uniformClock a b (liftedInput i p).1.1)
      (uniformClock a b (liftedInput i p).1.1 + gridPhysicalStep (N := N) a b p.2.1)
      (liftedInput i p).1.2 := by
  change rowScore Tr φ _ (physicalTime a ((b-a)/N) (nextSite (liftedInput i p).1.1 p.2.1)) _ = _
  rw [physicalTime_nextSite_of_admissible a ((b-a)/N) _ _ had]; rfl

theorem analyticPanel_pairRows_admissible (prior : Measure V) [IsProbabilityMeasure prior]
    {C η a b : ℝ} (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 ≤ η) (hab : a ≤ b) (hN : 0 < N) (t : Site N) (j : Level J)
    (had : admissible t j) (z : V) :
    pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm hη N) (t,j) z =
    reverseTransitionKernel (a := uniformClock a b t)
      (b := uniformClock a b t + gridPhysicalStep (N := N) a b j)
      prior hC hm hη (le_add_of_nonneg_right (gridPhysicalStep_nonneg hab j)) z := by
  have ht : t ≤ nextSite t j := by
    change t.val ≤ (nextSite t j).val
    rw [nextSite_admissible _ _ had]; omega
  have he : uniformClock a b (nextSite t j) = uniformClock a b t + gridPhysicalStep (N := N) a b j :=
    physicalTime_nextSite_of_admissible a ((b-a)/N) _ _ had
  exact (analyticPanelGrid_row prior hC hm hη hab hN ht z).trans (by simp only [he])

/-- Converts a physical good-row inequality into exactly the conditional finite-`M`
premise in `analyticPanel_output_hellinger_le_score_bad_budget`. -/
theorem analyticPanel_liveLoss_admissible_of_physical (prior : Measure V) [IsProbabilityMeasure prior]
    {C η a b : ℝ} (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 ≤ η) (hab : a ≤ b) (hN : 0 < N) (impl : Addr N J → Kernel (V × A) V)
    [∀ j,IsMarkovKernel (impl j)] (i : ℕ) (p : Observed N J V A i)
    (ha : (liftedInput i p).1.1.val < N) (had : admissible (liftedInput i p).1.1 p.2.1)
    (φ : ℝ × V → ℝ≥0∞) {d c : ℝ}
    (H : let st := (liftedInput i p).1
      let s := uniformClock a b st.1
      let h := gridPhysicalStep (N := N) a b p.2.1
      ∀ M : ℝ, 0 ≤ M → rowScore (panelTrAll prior hC hm hη b) φ s (s+h) st.2 ≤ ENNReal.ofReal M →
        squaredHellinger (reverseTransitionKernel (a := s) (b := s+h) prior hC hm hη
            (le_add_of_nonneg_right (gridPhysicalStep_nonneg hab p.2.1)) st.2)
          (impl (st.1,p.2.1) (st.2,p.2.2)) ≤ d+c*M) :
    ∀ M : ℝ, 0 ≤ M → observedRowScore (panelTrAll prior hC hm hη b) φ (uniformClock a b) i p ≤ ENNReal.ofReal M →
      liveLoss (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm hη N)) impl i p ≤ d+c*M := by
  intro M hM hcost
  rw [observedRowScore_admissible _ _ _ _ _ _ had] at hcost
  have hh := H M hM hcost
  simp only [liveLoss,ha,ite_true]
  exact (show squaredHellinger _ _ = _ from by
    congr 1; exact analyticPanel_pairRows_admissible prior hC hm hη hab hN _ _ had _).le.trans hh

end SqrtDiffusion.NovemberGridPadding.SinglePath
