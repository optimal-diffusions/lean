import SqrtDiffusion.Diffusion.DyadicOperatorIntegral
import SqrtDiffusion.Legacy.Diffusion.ReverseCompactTestTime
import SqrtDiffusion.Legacy.Diffusion.ReverseDriftMeshEnergy

/-! # Actual left-gradient drift quadrature on the labelled Brownian experiment -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseDyadicGradientDrift (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b) (hst : s≤t)
    (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), fderiv ℝ f (reverseHistoryValue prior hD hm heta hab x
    (dyadicMeshTime s t hst n k.castSucc) ω)
    (reverseDriftIncrement prior hD hm heta hab x
      (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)

omit [MeasurableSpace H] in
theorem reverseDyadicGradientDrift_eq_operator (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s≤t) (n : ℕ) (ω : H × VectorPath a b ι) :
    reverseDyadicGradientDrift prior hD hm heta hab x f s t hst n ω =
      dyadicLeftOperatorIntegral
        (fun u => fderiv ℝ f (reverseHistoryExtendedValue prior hD hm heta hab x u ω))
        (fun u => reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)) s.val t.val n := by
  unfold reverseDyadicGradientDrift dyadicLeftOperatorIntegral
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have he := reverseHistoryExtendedValue_of_mem prior hD hm heta hab x
    (dyadicMeshTime s t hst n k.castSucc).2 ω
  change reverseHistoryExtendedValue prior hD hm heta hab x (dyadicMeshPoint s.val t.val n k.val) ω = _ at he
  dsimp only
  rw [he]
  rfl

variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem integrable_reverseDyadicGradientDrift (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) (n : ℕ) :
    Integrable (reverseDyadicGradientDrift prior hD hm heta hab x f s t hst n)
      (μ.prod (vectorPathLaw hab ι)) := by
  apply integrable_finsetSum
  intro k _
  exact Channel.integrable_compactTest_fderiv_apply hf hc
    (adapted_reverseHistoryValue prior hD hm heta hab x hx _ |>.mono
      ((brownianHistoryFiltration hab).le _) le_rfl)
    ((memLp_reverseDriftIncrement_two prior hD hm heta hab x μ hx hx2 _ _).integrable (by norm_num))

omit hf hc in
theorem integrable_reverseHistoryDriftNorm (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Integrable (fun ω => ∫ u in a..b,‖reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)‖)
      (μ.prod (vectorPathLaw hab ι)) := by
  have hi := ((memLp_reverseHistoryDriftOnTime prior hD hm heta hab μ hx hx2).integrable
    (by norm_num)).norm.integral_prod_right
  simpa only [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc] using hi

theorem integral_reverseTimeGradientDrift_swap (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) :
    (∫ ω,(∫ u in s.val..t.val,fderiv ℝ f
        (reverseHistoryExtendedValue prior hD hm heta hab x u ω)
        (reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω))) ∂μ.prod (vectorPathLaw hab ι)) =
      ∫ u in s.val..t.val,∫ ω,fderiv ℝ f
        (reverseHistoryExtendedValue prior hD hm heta hab x u ω)
        (reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)) ∂μ.prod (vectorPathLaw hab ι) := by
  have hi := (integrable_reverseTimeGradientDrift prior hD hm heta hab x μ hf hc hx hx2).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set volume (Icc_subset_Icc s.2.1 t.2.2)) le_rfl)
  have he := integral_integral_swap
    (f := fun u ω => fderiv ℝ f (reverseHistoryExtendedValue prior hD hm heta hab x u ω)
      (reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω))) hi
  simpa only [intervalIntegral.integral_of_le hst,integral_Icc_eq_integral_Ioc] using he.symm

theorem tendsto_integral_reverseDyadicGradientDrift (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) :
    Tendsto (fun n => ∫ ω,reverseDyadicGradientDrift prior hD hm heta hab x f s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)) atTop
      (𝓝 (∫ ω,(∫ u in s.val..t.val,fderiv ℝ f
        (reverseHistoryExtendedValue prior hD hm heta hab x u ω)
        (reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω))) ∂μ.prod (vectorPathLaw hab ι))) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  apply tendsto_integral_of_dominated_convergence
    (fun ω => C₁*(∫ u in a..b,‖reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)‖))
  · intro n
    exact (integrable_reverseDyadicGradientDrift prior hD hm heta hab x μ hf hc hx hx2 s t hst n).aestronglyMeasurable
  · exact (integrable_reverseHistoryDriftNorm prior hD hm heta hab x μ hx hx2).const_mul C₁
  · intro n
    exact Filter.Eventually.of_forall (fun ω => by
      rw [reverseDyadicGradientDrift_eq_operator]
      have hv := continuous_reverseHistoryDriftOnTime prior hD hm heta hab x ω
      have hb := dyadicLeftOperatorIntegral_norm_le
        (A := fun u => fderiv ℝ f (reverseHistoryExtendedValue prior hD hm heta hab x u ω))
        hv hst n (fun _ _ => b₁ _)
      apply hb.trans
      apply mul_le_mul_of_nonneg_left _ h₁
      exact intervalIntegral.integral_mono_interval (μ := volume) s.2.1 hst t.2.2
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hv.norm.intervalIntegrable a b))
  · exact Filter.Eventually.of_forall (fun ω => by
      simp_rw [reverseDyadicGradientDrift_eq_operator]
      exact tendsto_dyadicLeftOperatorIntegral
        ((Channel.continuous_compactTest_fderiv hf).comp
          (continuous_reverseHistoryExtendedValue prior hD hm heta hab x ω))
        (continuous_reverseHistoryDriftOnTime prior hD hm heta hab x ω) hst)

/-- The genuine joint L1 identity rewrites the limit into time-first form. -/
theorem tendsto_integral_reverseDyadicGradientDrift_timeIntegral
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s≤t) :
    Tendsto (fun n => ∫ ω,reverseDyadicGradientDrift prior hD hm heta hab x f s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)) atTop
      (𝓝 (∫ u in s.val..t.val,∫ ω,fderiv ℝ f
        (reverseHistoryExtendedValue prior hD hm heta hab x u ω)
        (reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)) ∂μ.prod (vectorPathLaw hab ι))) := by
  rw [← integral_reverseTimeGradientDrift_swap prior hD hm heta hab x μ hf hc hx hx2 s t hst]
  exact tendsto_integral_reverseDyadicGradientDrift prior hD hm heta hab x μ hf hc hx hx2 s t hst

end SqrtDiffusion.Diffusion
