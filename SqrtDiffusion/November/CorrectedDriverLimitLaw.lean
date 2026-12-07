import SqrtDiffusion.November.CorrectedDriverChannelLaw

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver

private theorem limit_unique {S : Type*} [MeasurableSpace S] [PseudoMetricSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {f g : ℕ→ProbabilityMeasure S} {μ ν : ProbabilityMeasure S}
    (hf : Tendsto f atTop (𝓝 μ)) (hg : Tendsto g atTop (𝓝 ν))
    (gap : ∀ s,MeasurableSet s→Tendsto (fun n => |(f n : Measure S).real s-(g n : Measure S).real s|) atTop (𝓝 0)) :
    μ=ν := by
  apply tendsto_nhds_unique hf
  apply tendsto_of_forall_isClosed_limsup_le'
  intro s cs
  let d n := |(f n : Measure S).real s-(g n : Measure S).real s|
  have dd : Tendsto (fun n => ENNReal.ofReal (d n)) atTop (𝓝 0) := by
    have t := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp (gap s cs.measurableSet)
    rw [ENNReal.ofReal_zero] at t
    exact t
  let u := fun n => (g n : Measure S) s
  let v := fun n => ENNReal.ofReal (d n)
  have bound (n : ℕ) : (f n : Measure S) s≤(u+v) n := by
    change _≤(g n : Measure S) s+ENNReal.ofReal (d n)
    rw [←ofReal_measureReal (μ:=(f n : Measure S)),←ofReal_measureReal (μ:=(g n : Measure S)),
      ←ENNReal.ofReal_add measureReal_nonneg (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((f n : Measure S).real s-(g n : Measure S).real s)])
  apply (limsup_le_limsup (Eventually.of_forall bound)).trans
  rw [ENNReal.limsup_add_of_right_tendsto_zero dd u]
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hg cs

variable {ι S : Type*} [Fintype ι] [MeasurableSpace S] [PseudoMetricSpace S]
  [BorelSpace S] [SecondCountableTopology S] [T2Space S] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι

/-- Any common measurable observation of the actual nodal arrays transfers
to the two physical probability spaces when its samplewise limits exist. -/
theorem nodal_limit_law (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a<b)
    (m : (n : ℕ) → (Fin (2^n+1)→E)→S) (mm : ∀ n,Measurable (m n))
    (X Y : Ω→S) (mX : Measurable X) (mY : Measurable Y)
    (limX : ∀ w,Tendsto (fun n => m n (forwardNodes π₀ η hab.le n w)) atTop (𝓝 (X w)))
    (limY : ∀ w,Tendsto (fun n => m n (reversedNodes π₀ η hab.le n w)) atTop (𝓝 (Y w))) :
    ((outputLaw π₀ a).prod (vectorPathLaw hab.le ι)).map X =
      ((outputLaw π₀ b).prod (vectorPathLaw hab.le ι)).map Y := by
  let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
  let Q := (outputLaw π₀ b).prod (vectorPathLaw hab.le ι)
  let A := forwardNodes π₀ η hab.le
  let B := reversedNodes π₀ η hab.le
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have ma := forwardNodes_measurable π₀ h₂ η hab.le
  have mb (n : ℕ) : Measurable (B n) := measurable_pi_iff.mpr fun i =>
    (gaussianEuler_adapted _ (measurable_backwardMean π₀ h₂ η hab.le n) (sqrt (2*η)) hab.le n i.rev).mono
      ((brownianHistoryFiltration hab.le).le _) le_rfl
  have f := tendstoInDistribution_of_ae_tendsto (μ':=P) (X:=fun n => m n ∘ A n)
    (fun n => ((mm n).comp (ma n)).aemeasurable) mX.aemeasurable (ae_of_all _ limX)
  have g := tendstoInDistribution_of_ae_tendsto (μ':=Q) (X:=fun n => m n ∘ B n)
    (fun n => ((mm n).comp (mb n)).aemeasurable) mY.aemeasurable (ae_of_all _ limY)
  apply congrArg ProbabilityMeasure.toMeasure (limit_unique f.tendsto g.tendsto ?_)
  intro s ms
  have h := nodal_event_gap_tendsto π₀ hD hm ep hab (fun n => m n ⁻¹' s) (fun n => mm n ms)
  apply h.congr'
  filter_upwards with n
  change |(P.map (A n)).real (m n ⁻¹' s)-(Q.map (B n)).real (m n ⁻¹' s)| =
    |(P.map (m n ∘ A n)).real s-(Q.map (m n ∘ B n)).real s|
  have fa : (P.map (A n)).map (m n)=P.map (m n ∘ A n) := Measure.map_map (mm n) (ma n)
  have fb : (Q.map (B n)).map (m n)=Q.map (m n ∘ B n) := Measure.map_map (mm n) (mb n)
  rw [←fa,←fb]
  simp only [measureReal_def,Measure.map_apply (mm n) ms]

end SqrtDiffusion.November.CorrectedDriver
