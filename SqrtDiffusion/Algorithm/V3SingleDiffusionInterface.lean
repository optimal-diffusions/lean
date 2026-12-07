import SqrtDiffusion.Algorithm.V3SamplerChainDef

/-! # Single comparison diffusion: the frozen interface (slice S0 of package P-C)

`top_down_proof.tex`, Lemma `lem:comparison-exact`, clause (a).  The comparison process is realized from *one* exact
reverse diffusion `Z` and a seed tape independent of `Z`.  Two data structures isolate the two ingredients of the
realization, so that the abstract realization lemma and the concrete sampler can be proved against them separately.

* `ExplicitStep`: the sampler's one-round kernel `K : Kernel Rcd Rcd` of recorded states (`Rcd` = records) is *explicit*:
  a record `r` is advanced by a seed `ξ ∼ ν` and a draw `z'` from the exact transition `Tr_{Tm r}(Rd r, St r)`, through a
  measurable update map `G`.  (`Tm r` = visited time, `St r` = visited state, `Rd r` = the next recorded time.)
* `PathMarkov`: the exact diffusion `Zp`, defined on a probability space `(Ω, P)`, is Markov for a filtration `Fil`
  with transition kernels `Tr`, in the *joint* form, i.e. against test functions `Γ(ω, w)` that are
  `Fil τ ⊗ Borel`-measurable.  `PathMarkov.markov_of` is the form with a `Fil τ`-measurable random element `Y`.

Remarks on the interface (deviations from the read-only plan):
* `PathMarkov` takes a bare family of kernels `Tr : ℝ → Kernel (ℝ × E) E` rather than a `TransFamily`; the realization
  lemma applies it to `tf.Tr`.  This lets the single-strength panel (slice S0, `V3SingleDiffusionRegion`) instantiate it
  without constructing Chapman-Kolmogorov and marginals.
* The Markov field is stated over `Ω × E` with the product σ-algebra `Fil τ ⊗ Borel`, which avoids quantifying over a type
  `Y'` inside a structure field (universe issue); the `Y'` form is the derived `markov_of`.
* The records type is `Rcd` (the plan's letter `R` is also used for ℝ).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Sampler

/-- **The explicit-step data of a Markov-in-last-record chain.**  The kernel `K` is the one-round transition of the
last record; it is explicit through `G`, the seed law `ν` and the exact transition family `tf`. -/
structure ExplicitStep {Rcd E Xi : Type*} [MeasurableSpace Rcd] [MeasurableSpace E] [MeasurableSpace Xi]
    {q : ℝ → Measure E} {uMin uMax : ℝ} (tf : TransFamily q uMin uMax)
    (ν : Measure Xi) [IsProbabilityMeasure ν] where
  /-- Visited time, visited state, and the next recorded time of a record. -/
  Tm : Rcd → ℝ
  St : Rcd → E
  Rd : Rcd → ℝ
  /-- The update: seed `ξ`, exact transition draw `z'` (law `Tr_{Tm r}(Rd r, St r)`). -/
  G : Rcd → Xi × E → Rcd
  /-- The one-round kernel. -/
  K : Kernel Rcd Rcd
  /-- The countable set of times through which the transition kernels of `tf` are decomposed. -/
  T : Set ℝ
  countable_T : T.Countable
  T_sub : T ⊆ Icc uMin uMax
  Tm_mem : ∀ r, Tm r ∈ T
  Rd_mem : ∀ r, Rd r ∈ T
  Tm_le_Rd : ∀ r, Tm r ≤ Rd r
  measurable_Tm : Measurable Tm
  measurable_St : Measurable St
  measurable_Rd : Measurable Rd
  measurable_G : Measurable (fun p : Rcd × (Xi × E) => G p.1 p.2)
  /-- (H1) the new record is visited at the recorded time. -/
  Tm_G : ∀ r ξ z', Tm (G r (ξ, z')) = Rd r
  /-- (H2) the new record is visited at the drawn state, whenever the draw is not an artefact of a null move. -/
  St_G : ∀ r ξ z', (z' = St r ∨ Tm r < Rd r) → St (G r (ξ, z')) = z'
  /-- (H3) the one-round kernel is explicit. -/
  step : ∀ r, K r = (ν.prod (tf.Tr (Tm r) (Rd r, St r))).map (G r)
  /-- The initial record, as a function of the initial state `z ∼ q_{uMin}`. -/
  r1 : E → Rcd
  measurable_r1 : Measurable r1
  Tm_r1 : ∀ z, Tm (r1 z) = uMin
  St_r1 : ∀ z, St (r1 z) = z

namespace ExplicitStep

variable {Rcd E Xi : Type*} [MeasurableSpace Rcd] [MeasurableSpace E] [MeasurableSpace Xi]
  {q : ℝ → Measure E} {uMin uMax : ℝ} {tf : TransFamily q uMin uMax}
  {ν : Measure Xi} [IsProbabilityMeasure ν] (S : ExplicitStep (Rcd := Rcd) tf ν)

theorem measurable_G_right (r : Rcd) : Measurable (S.G r) :=
  S.measurable_G.comp (measurable_const.prodMk measurable_id)

theorem Tm_mem_Icc (r : Rcd) : S.Tm r ∈ Icc uMin uMax := S.T_sub (S.Tm_mem r)

theorem Rd_mem_Icc (r : Rcd) : S.Rd r ∈ Icc uMin uMax := S.T_sub (S.Rd_mem r)

/-- The one-round kernel is Markov (a consequence of `step`). -/
theorem isMarkovKernel : IsMarkovKernel S.K :=
  ⟨fun r => by
    rw [S.step r]
    infer_instance⟩

/-- Measurability of the transition integrals along the records, by decomposition over the countable set `T`
(the pattern of `AdaptiveChain.measurable_lintegral_Tr`). -/
theorem measurable_lintegral_Tr (h : (ℝ × E) × E → ℝ≥0∞) (hh : Measurable h) :
    Measurable (fun r : Rcd => ∫⁻ w, h ((S.Rd r, S.St r), w) ∂tf.Tr (S.Tm r) (S.Rd r, S.St r)) := by
  have := S.countable_T.to_subtype
  have key : Measurable (fun p : S.T × (ℝ × E) => ∫⁻ w, h (p.2, w) ∂tf.Tr p.1 p.2) :=
    measurable_from_prod_countable_right fun t => Measurable.lintegral_kernel_prod_right' (κ := tf.Tr t) hh
  exact key.comp ((S.measurable_Tm.subtype_mk (h := S.Tm_mem)).prodMk
    (S.measurable_Rd.prodMk S.measurable_St))

end ExplicitStep

/-- **The Markov property of the exact diffusion for a filtration, in joint form.**  `Zp u ω` is the diffusion at the
time `u`, `Fil τ` its filtration (monotone and contained in the ambient σ-algebra on `[uMin, uMax]`), and for
`uMin ≤ τ ≤ s ≤ uMax` and every test function `Γ(ω, w)` that is `Fil τ ⊗ Borel`-measurable,
`E Γ(·, Z_s) = E ∫ Γ(·, w) Tr_τ(s, Z_τ)(dw)`. -/
structure PathMarkov {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Tr : ℝ → Kernel (ℝ × E) E) (uMin uMax : ℝ) where
  Fil : ℝ → MeasurableSpace Ω
  Fil_le : ∀ t, uMin ≤ t → t ≤ uMax → Fil t ≤ mΩ
  Fil_mono : ∀ s t, uMin ≤ s → s ≤ t → t ≤ uMax → Fil s ≤ Fil t
  Zp : ℝ → Ω → E
  measurable_Zp : Measurable (fun p : ℝ × Ω => Zp p.1 p.2)
  adapted : ∀ u τ, uMin ≤ u → u ≤ τ → τ ≤ uMax → Measurable[Fil τ] (Zp u)
  markov : ∀ τ s, uMin ≤ τ → τ ≤ s → s ≤ uMax → ∀ Γ : Ω × E → ℝ≥0∞,
    Measurable[(Fil τ).prod mE] Γ →
      ∫⁻ ω, Γ (ω, Zp s ω) ∂P = ∫⁻ ω, ∫⁻ w, Γ (ω, w) ∂Tr τ (s, Zp τ ω) ∂P

namespace PathMarkov

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Tr : ℝ → Kernel (ℝ × E) E} {uMin uMax : ℝ}
  (M : PathMarkov P Tr uMin uMax)

theorem measurable_Zp_at (u : ℝ) : Measurable (M.Zp u) :=
  M.measurable_Zp.comp (measurable_const.prodMk measurable_id)

/-- The Markov property for a `Fil τ`-measurable random element `Y` (the form used for histories). -/
theorem markov_of {τ s : ℝ} (hτ : uMin ≤ τ) (hτs : τ ≤ s) (hs : s ≤ uMax)
    {Y' : Type*} [MeasurableSpace Y'] (Y : Ω → Y') (hY : Measurable[M.Fil τ] Y)
    (Γ : Y' × E → ℝ≥0∞) (hΓ : Measurable Γ) :
    ∫⁻ ω, Γ (Y ω, M.Zp s ω) ∂P = ∫⁻ ω, ∫⁻ w, Γ (Y ω, w) ∂Tr τ (s, M.Zp τ ω) ∂P := by
  have hm : Measurable[(M.Fil τ).prod mE] (fun p : Ω × E => Γ (Y p.1, p.2)) :=
    hΓ.comp ((hY.comp (@measurable_fst Ω E (M.Fil τ) mE)).prodMk (@measurable_snd Ω E (M.Fil τ) mE))
  exact M.markov τ s hτ hτs hs _ hm

end PathMarkov

end SqrtDiffusion.Algorithm.V3Sampler
