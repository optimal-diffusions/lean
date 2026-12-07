import SqrtDiffusion.Legacy.Diffusion.ReverseCompactTestTime
import SqrtDiffusion.Diffusion.DyadicRiemann

/-! # Genuine expected-Laplacian quadrature along the actual constructed path -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)
variable (μ : Measure H) [IsProbabilityMeasure μ]

def reverseDyadicExpectedLaplacian (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b)
    (hst : s≤t) (n : ℕ) : ℝ :=
  dyadicMeshWidth s.val t.val n * ∑ k : Fin (2^n),
    ∫ ω,Channel.compactTestLaplacian f
      (reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω)
      ∂μ.prod (vectorPathLaw hab ι)

omit [IsProbabilityMeasure μ] in
theorem reverseDyadicExpectedLaplacian_eq_riemann (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s≤t) (n : ℕ) :
    reverseDyadicExpectedLaplacian prior hD hm heta hab x μ f s t hst n=
      dyadicLeftRiemannSum (fun u => ∫ ω,Channel.compactTestLaplacian f
        (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι)) s.val t.val n := by
  unfold reverseDyadicExpectedLaplacian dyadicLeftRiemannSum
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => by
    have he := reverseHistoryExtendedValue_of_mem prior hD hm heta hab x
      (dyadicMeshTime s t hst n k.castSucc).2 ω
    exact congrArg (Channel.compactTestLaplacian f) he.symm)

theorem tendsto_reverseDyadicExpectedLaplacian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hx : Measurable x)
    (s t : Icc a b) (hst : s≤t) :
    Tendsto (reverseDyadicExpectedLaplacian prior hD hm heta hab x μ f s t hst) atTop
      (𝓝 (∫ u in s.val..t.val,∫ ω,Channel.compactTestLaplacian f
        (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι))) := by
  change Tendsto (fun n => reverseDyadicExpectedLaplacian prior hD hm heta hab x μ f s t hst n) atTop _
  simp_rw [reverseDyadicExpectedLaplacian_eq_riemann]
  exact tendsto_dyadicLeftRiemannSum
    (continuous_integral_reverseHistory_laplacian prior hD hm heta hab x μ hf hc hx) hst

end SqrtDiffusion.Diffusion
