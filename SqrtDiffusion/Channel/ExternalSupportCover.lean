import SqrtDiffusion.Channel.IntrinsicDimension
import SqrtDiffusion.Channel.GaussianDensity
open MeasureTheory Set
open scoped NNReal ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma external_support_cover_positive (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    0 < Metric.externalCoveringNumber r μ.support :=
  Metric.externalCoveringNumber_pos_iff.mpr (μ.nonempty_support (NeZero.ne μ))
lemma external_support_cover_witness (μ : Measure E) [IsProbabilityMeasure μ]
    (r : ℝ≥0) {n : ℕ} (hn : Metric.externalCoveringNumber r μ.support = n) :
    1 ≤ n ∧ ∃ c : Fin n → E, ∀ᵐ x ∂μ, ∃ i, ‖x-c i‖ ≤ (r:ℝ) := by
  classical
  have hnpos : 0 < n := by
    have hp := external_support_cover_positive μ r
    rw [hn] at hp
    exact_mod_cast hp
  refine ⟨hnpos, ?_⟩
  obtain ⟨C,hC,hcov,hcard⟩ := exists_finite_externalCover r μ.support (by rw [hn]; simp)
  let := hC.fintype
  have hcn : Fintype.card C = n := by
    have he : (Fintype.card C : ℕ∞) = n := (Set.coe_fintypeCard C).trans (hcard.trans hn)
    exact_mod_cast he
  let e : Fin n ≃ C := (finCongr hcn.symm).trans (Fintype.equivFin C).symm
  refine ⟨fun i => (e i : E), ?_⟩
  filter_upwards [μ.support_mem_ae] with x hx
  obtain ⟨y,hy,hxy⟩ := hcov hx
  refine ⟨e.symm ⟨y,hy⟩, ?_⟩
  simp only [Equiv.apply_symm_apply]
  have hd : dist x y ≤ (r:ℝ) := by
    change edist x y ≤ (r:ℝ≥0∞) at hxy
    rw [edist_dist] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff r.coe_nonneg).mp (by simpa using hxy)
  simpa only [dist_eq_norm] using hd
end SqrtDiffusion.Channel
