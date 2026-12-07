import SqrtDiffusion.Complexity.V3Count.Mean

/-! # Markov's inequality for the segment integral of `tr 𝒮_h(C_u)` (`lem:auxiliary-failures`)

`docs/implementation/V3-count.md`.  Let `ν` be a measure of starting points (`q_s`), `Γ` a measurable set of
starting points, `x_E, Δ` measurable maps (the Euler look-ahead point and the displacement of an auxiliary
point), `x_θ(z) = x_E(z) + θΔ(z)`, and suppose the segment domination `(ν|_Γ)∘x_θ⁻¹ ≤ c q_u` for every
`θ ∈ [0,1]` (`prop:exact-domination`).  Then, with `Φ(z) = ∫₀¹ tr 𝒮_h(C_u(x_θ(z))) dθ`,

  `ν{z ∈ Γ : T ≤ Φ(z)} ≤ c Δ_h(u)/(h T)`         (`segment_markov`),

by Markov's inequality, Tonelli's theorem and `E_{q_u} tr 𝒮_h(C_u) ≤ Δ_h(u)/h` (`lem:mmse-increment`). -/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Complexity.V3Mmse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The segment integral `Φ(z) = ∫₀¹ tr 𝒮_h(C_u(x_E(z) + θΔ(z))) dθ`, as a lower integral. -/
def segmentTrace (u h : ℝ) (xE Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    ℝ≥0∞ :=
  ∫⁻ θ in Ioc (0 : ℝ) 1,
    ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (xE z + θ • Δ z))))

theorem measurable_segmentTrace (u h : ℝ) {xE Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hxE : Measurable xE) (hΔ : Measurable Δ) : Measurable (segmentTrace prior u h xE Δ) := by
  unfold segmentTrace
  have hf : Measurable (fun p : EuclideanSpace ℝ ι × ℝ =>
      ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (xE p.1 + p.2 • Δ p.1))))) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_trace_Smat prior u h).comp ?_)
    exact (hxE.comp measurable_fst).add (measurable_snd.smul (hΔ.comp measurable_fst))
  exact hf.lintegral_prod_right'

/-- **Markov's inequality for the segment integral.** -/
theorem segment_markov {ν : Measure (EuclideanSpace ℝ ι)} [SFinite ν] {Γ : Set (EuclideanSpace ℝ ι)}
    (hΓ : MeasurableSet Γ) {xE Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hxE : Measurable xE) (hΔ : Measurable Δ) (u h c : ℝ) (hh : 0 < h) (hc : 0 ≤ c)
    (hdom : ∀ θ ∈ Icc (0 : ℝ) 1, (ν.restrict Γ).map (fun z => xE z + θ • Δ z) ≤
      ENNReal.ofReal c • Channel.outputLaw prior u)
    {T : ℝ} (hT : 0 < T) :
    ν {z | z ∈ Γ ∧ ENNReal.ofReal T ≤ segmentTrace prior u h xE Δ z} ≤
      ENNReal.ofReal (c * (mmseDecrement prior h u / h) / T) := by
  have hΦ := measurable_segmentTrace prior u h hxE hΔ
  have hset : {z | z ∈ Γ ∧ ENNReal.ofReal T ≤ segmentTrace prior u h xE Δ z} =
      {z | ENNReal.ofReal T ≤ segmentTrace prior u h xE Δ z} ∩ Γ := by
    ext z; simp [and_comm]
  have hT0 : ENNReal.ofReal T ≠ 0 := by simpa using hT
  have hmark := meas_ge_le_lintegral_div (μ := ν.restrict Γ) hΦ.aemeasurable hT0 ENNReal.ofReal_ne_top
  rw [Measure.restrict_apply' hΓ] at hmark
  rw [hset]
  refine hmark.trans ?_
  -- Tonelli
  set F : EuclideanSpace ℝ ι → ℝ → ℝ≥0∞ := fun z θ =>
    ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (xE z + θ • Δ z)))) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = fun p : EuclideanSpace ℝ ι × ℝ =>
      ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u (xE p.1 + p.2 • Δ p.1)))) := by
      funext p; rfl
    rw [this]
    refine ENNReal.measurable_ofReal.comp ((measurable_trace_Smat prior u h).comp ?_)
    exact (hxE.comp measurable_fst).add (measurable_snd.smul (hΔ.comp measurable_fst))
  have hswap : ∫⁻ z in Γ, segmentTrace prior u h xE Δ z ∂ν =
      ∫⁻ θ in Ioc (0 : ℝ) 1, ∫⁻ z in Γ, F z θ ∂ν := by
    unfold segmentTrace
    exact lintegral_lintegral_swap (μ := ν.restrict Γ) (ν := volume.restrict (Ioc (0 : ℝ) 1))
      hFm.aemeasurable
  have hint : ∫⁻ z, ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u z)))
      ∂Channel.outputLaw prior u ≤ ENNReal.ofReal (mmseDecrement prior h u / h) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_trace_Smat prior u hh)
      (Filter.Eventually.of_forall fun z => trace_Smat_nonneg
        (Posterior.channelCovMat_posSemidef prior u z) hh.le)]
    exact ENNReal.ofReal_le_ofReal (integral_trace_Smat_le prior u hh)
  have hinner : ∀ θ ∈ Ioc (0 : ℝ) 1, ∫⁻ z in Γ, F z θ ∂ν ≤
      ENNReal.ofReal c * ENNReal.ofReal (mmseDecrement prior h u / h) := by
    intro θ hθ
    have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have hxθ : Measurable (fun z => xE z + θ • Δ z) := hxE.add (hΔ.const_smul θ)
    have hg : Measurable (fun z : EuclideanSpace ℝ ι =>
        ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u z)))) :=
      ENNReal.measurable_ofReal.comp (measurable_trace_Smat prior u h)
    have e1 : ∫⁻ z in Γ, F z θ ∂ν =
        ∫⁻ x, ENNReal.ofReal (Matrix.trace (Smat h (Posterior.channelCovMat prior u x)))
          ∂((ν.restrict Γ).map (fun z => xE z + θ • Δ z)) := by
      rw [lintegral_map hg hxθ]
    rw [e1]
    refine (lintegral_mono' (hdom θ hθ') le_rfl).trans ?_
    rw [lintegral_smul_measure]
    rw [smul_eq_mul]
    gcongr
  have hbound : ∫⁻ z in Γ, segmentTrace prior u h xE Δ z ∂ν ≤
      ENNReal.ofReal c * ENNReal.ofReal (mmseDecrement prior h u / h) := by
    rw [hswap]
    calc ∫⁻ θ in Ioc (0 : ℝ) 1, ∫⁻ z in Γ, F z θ ∂ν
        ≤ ∫⁻ _θ in Ioc (0 : ℝ) 1, ENNReal.ofReal c * ENNReal.ofReal (mmseDecrement prior h u / h) :=
          setLIntegral_mono' measurableSet_Ioc hinner
      _ = ENNReal.ofReal c * ENNReal.ofReal (mmseDecrement prior h u / h) := by
        rw [setLIntegral_const]; simp
  refine (ENNReal.div_le_div_right hbound _).trans ?_
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_div_of_pos hT]

end SqrtDiffusion.Complexity.V3Count
