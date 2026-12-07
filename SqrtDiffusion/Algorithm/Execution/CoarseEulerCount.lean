import SqrtDiffusion.Algorithm.Execution.CoarseEulerObservation

/-! # Exact full-record count integrals without node independence -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal Classical
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H) (μ : Measure H)

theorem coarseEuler_countExpectation_eq_sum (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) (Dplus : ℝ) :
    (∫⁻ r, (coarseFirstRowBadCount prior Dplus r : ℝ≥0∞)
      ∂coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ) =
      ∑ i : Fin J, ∑ j : Fin J,
        coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
          {r | NominalScoreBad prior Dplus (coarseFirstRawEvent i j r)} := by
  have hr := measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg
  have hR := measurableSet_coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A hz h0 h1 hg hA
  have he (w : H) (hw : w ∈ coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A) :
      (coarseFirstRowBadCount prior Dplus (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) : ℝ≥0∞) =
      ∑ i : Fin J, ∑ j : Fin J, if NominalScoreBad prior Dplus
        (coarseFirstRawEvent i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) then (1 : ℝ≥0∞) else 0 := by
    rw [coarseFirstRowBadCount_ready prior hJ s h Cstar eps L ell Dplus (exactVarianceScore prior) z g0 g1 gs w hw.2.2.2]
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hm (i j : Fin J) : Measurable (fun w : H => if NominalScoreBad prior Dplus
      (coarseFirstRawEvent i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (hr (measurableSet_coarseFirstBad prior Dplus i j)) measurable_const
  rw [coarseEuler_kept_eq_map prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    lintegral_map (measurable_coarseFirstRowBadIntegrand prior Dplus) hr]
  calc
    _ = ∫⁻ w, ∑ i : Fin J, ∑ j : Fin J, if NominalScoreBad prior Dplus
        (coarseFirstRawEvent i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) then (1 : ℝ≥0∞) else 0
        ∂μ.restrict (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hR] with w hw
      exact he w hw
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_finsetSum _ (fun j _ => hm i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.map_apply hr (measurableSet_coarseFirstBad prior Dplus i j)]
      exact lintegral_indicator_one (hr (measurableSet_coarseFirstBad prior Dplus i j))

theorem coarseEuler_count_integrable [IsFiniteMeasure μ] (Dplus : ℝ) :
    Integrable (fun r : CoarseEulerRecord H J ι => (coarseFirstRowBadCount prior Dplus r : ℝ))
      (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ) :=
  natCount_integrable _ _ (measurable_coarseFirstRowBadCount prior Dplus) ((J^2 : ℕ) : ℝ)
    (ae_of_all _ fun r => by exact_mod_cast coarseFirstRowBadCount_le prior Dplus r)

theorem coarseEuler_countExpectation_ne_top [IsFiniteMeasure μ] (Dplus : ℝ) :
    (∫⁻ r, (coarseFirstRowBadCount prior Dplus r : ℝ≥0∞)
      ∂coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ) ≠ ∞ :=
  natCount_lintegral_ne_top _ _ ((J^2 : ℕ) : ℝ)
    (ae_of_all _ fun r => by exact_mod_cast coarseFirstRowBadCount_le prior Dplus r)

end SqrtDiffusion.Algorithm.Execution
