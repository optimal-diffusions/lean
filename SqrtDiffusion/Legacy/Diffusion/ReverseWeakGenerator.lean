import SqrtDiffusion.Legacy.Diffusion.ReverseTaylorErrorLimit

/-! # The genuine static weak generator equation of the constructed reverse path

All expectations use the original labelled Brownian product. No current
marginal law, quadratic-variation certificate or convergence hypothesis is input.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)
variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem integral_reverseTimeGenerator_split (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) :
    (∫ u in s.val..t.val,∫ ω,channelGenerator prior eta u f
      (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι))=
    (∫ u in s.val..t.val,∫ ω,fderiv ℝ f
      (reverseHistoryExtendedValue prior hD hm heta hab x u ω)
      (reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)) ∂μ.prod (vectorPathLaw hab ι))+
    eta*(∫ u in s.val..t.val,∫ ω,Channel.compactTestLaplacian f
      (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let T := volume.restrict (Icc s.val t.val)
  have hsub : T.prod P≤(volume.restrict (Icc a b)).prod P :=
    Measure.prod_mono (Measure.restrict_mono_set volume (Icc_subset_Icc s.2.1 t.2.2)) le_rfl
  have hG := (integrable_reverseTimeGradientDrift prior hD hm heta hab x μ hf hc hx hx2).mono_measure hsub
  have hL := (Channel.integrable_compactTestLaplacian_comp (μ := T.prod P) hf hc
    (measurable_reverseHistoryExtendedValue prior hD hm heta hab x hx))
  have hGen : Integrable (fun p : ℝ × (H × VectorPath a b ι) => channelGenerator prior eta p.1 f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2)) (T.prod P) := hG.add (hL.const_mul eta)
  simp only [intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc]
  rw [← integral_prod (f := fun p : ℝ × (H × VectorPath a b ι) => channelGenerator prior eta p.1 f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2)) hGen,
    ← integral_prod (f := fun p : ℝ × (H × VectorPath a b ι) => fderiv ℝ f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2)
      (reverseHistoryDriftOnTime prior hD hm heta hab x p)) hG,
    ← integral_prod (f := fun p : ℝ × (H × VectorPath a b ι) => Channel.compactTestLaplacian f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2)) hL]
  change (∫ p : ℝ × (H × VectorPath a b ι), fderiv ℝ f
      (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2)
      (reverseHistoryDriftOnTime prior hD hm heta hab x p)+
      eta*Channel.compactTestLaplacian f (reverseHistoryExtendedValue prior hD hm heta hab x p.1 p.2) ∂T.prod P)=_
  rw [integral_add hG (hL.const_mul eta),integral_const_mul]

/-- The expected actual generator has a genuine interval integral. -/
theorem intervalIntegrable_reverseHistoryGenerator (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) :
    IntervalIntegrable (fun u => ∫ ω,channelGenerator prior eta u f
      (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι)) volume s.val t.val := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
  exact (integrable_reverseTimeGenerator prior hD hm heta hab x μ hf hc hx hx2).integral_prod_left.mono_measure
    (Measure.restrict_mono_set volume (Icc_subset_Icc s.2.1 t.2.2))

theorem reverseHistory_weak_generator (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) :
    (∫ ω,f (reverseHistoryValue prior hD hm heta hab x t ω) ∂μ.prod (vectorPathLaw hab ι))-
      (∫ ω,f (reverseHistoryValue prior hD hm heta hab x s ω) ∂μ.prod (vectorPathLaw hab ι))=
    ∫ u in s.val..t.val,∫ ω,channelGenerator prior eta u f
      (reverseHistoryExtendedValue prior hD hm heta hab x u ω) ∂μ.prod (vectorPathLaw hab ι) := by
  rw [integral_reverseTimeGenerator_split prior hD hm heta hab x μ hf hc hx hx2 s t hst]
  have hDlim := tendsto_integral_reverseDyadicGradientDrift_timeIntegral prior hD hm heta hab x μ hf hc hx hx2 s t hst
  have hLlim := tendsto_reverseDyadicExpectedLaplacian prior hD hm heta hab x μ hf hc hx s t hst
  have hElim := tendsto_integral_reverseDyadicTaylorError prior hD hm heta hab x μ hf hc hx hx2 s t hst
  have hlim := (hDlim.add (hLlim.const_mul eta)).add hElim
  simp only [add_zero] at hlim
  have hcst := hlim.congr' (Filter.Eventually.of_forall (fun n =>
    (integral_reverseMesh prior hD hm heta hab x μ hf hc hx hx2 s t hst n).symm))
  exact tendsto_nhds_unique tendsto_const_nhds hcst

end SqrtDiffusion.Diffusion
