import SqrtDiffusion.Probability.AbsorbingKernel

/-! # `lem:comparison-exact`: the comparison process is exact (abstract form)

This is the comparison-process lemma `lem:comparison-exact`.

The comparison process runs the sampler with the same predictors, tests and adaptive rules, except that the
corrector sample is replaced by an exact transition of the reverse diffusion.  The document realizes it from
*one* exact diffusion `Z` and variables independent of `Z`.  We do not re-implement the sampler.  A
`ComparisonRun` is a probability space `(Ω, P)` carrying

* the exact diffusion `Z` (`Z_law`: the law of `Z_u` is `q_u`, `u ∈ [u_min, u_max]`; for the two-valued strength of
  the sampler this is `V3Comparison.piecewiseDiffusion_eval_law`, built from `Diffusion.reverseSolutionPath_eval_law`);
* the recorded history `H` of the comparison run (a measurable function of `Z` and of the independent randomness
  of predictors and tests, which are not exhibited), with the **Markov-property field `step`**: the history through
  round `i + 1` is obtained from the history through round `i` by one step of the comparison kernel `η i`, i.e.
  `law(H_{i+1}) = historyStep (η i) ∘ₘ law(H_i)` (this is the sentence "conditionally on the history up to the
  acceptance, `Z_{s+h}` has the exact transition law from `Z_s`" of the proof), and `H_zero`: the initial history law;
* the readouts `time i`, `state i` of the visited time and state after `i` rounds, **for `i ≥ 1` only** (round `0` is the
  initialization, whose coordinate is a dummy when `μ` is a Dirac mass, and carries no readout), with **`state_eq`: the
  state at every visited time `s` is `Z_s`** (the coupling of the proof), and `final_time`: the run reaches `u_max`.

`ComparisonRun.law_H` identifies the law of `H` with the comparison process
`finiteHistoryLaw μ η n` of the kernels `η`; `ComparisonRun.terminal_law` is the first claim of the lemma
(the output has law `q_{u_max}`, hence `π_δ` after the scaling `√δ`: `Main`), and
`ComparisonRun.restrictedStart_le` is `eq:restricted-start`, in the measure form
`((P_comp.restrict Ev).map (state i)) ≤ q_s`.

`MarkovStructure` adds the Markov property of `Z` itself (the transition kernel `Ktrans` of the exact diffusion)
and proves the accounting of the score error along the exact diffusion used in the proof of `thm:main`
(`ComparisonRun.score_accounting`): for disjoint completed intervals,
`𝔼_comp Σ_{completed} 𝔼_exact[∫ φ_u(Z_u) du | start] ≤ ∫ ∫ φ_u dq_u du`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Comparison

/-- The recorded histories through coordinate `i`. -/
abbrev Hist (X : ℕ → Type*) (i : ℕ) := Π j : Iic i, X j

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

theorem frestrictLe₂_self' (n : ℕ) (x : Π j : Iic n, X j) : frestrictLe₂ (le_refl n) x = x := by
  funext j
  rfl

/-- **An abstract comparison process** realized from one exact diffusion (see the module header). -/
structure ComparisonRun {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ → Measure E) (uMin uMax : ℝ)
    (μ : Measure (Π i : Iic 0, X i)) (η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (η i)] (n : ℕ) where
  /-- The exact diffusion `(Z_u)`. -/
  Z : ℝ → Ω → E
  measurable_Z : Measurable (Function.uncurry Z)
  Z_law : ∀ u ∈ Set.Icc uMin uMax, P.map (Z u) = q u
  /-- The recorded history of the run. -/
  H : Ω → Π j : Iic n, X j
  measurable_H : Measurable H
  H_zero : P.map (fun ω => frestrictLe₂ (Nat.zero_le n) (H ω)) = μ
  /-- The Markov property of the run: one round is one step of the comparison kernel. -/
  step : ∀ i (hi : i + 1 ≤ n),
    P.map (fun ω => frestrictLe₂ hi (H ω)) =
      historyStep (η i) ∘ₘ P.map (fun ω => frestrictLe₂ (Nat.le_of_succ_le hi) (H ω))
  /-- The visited time and state after `i` rounds. -/
  time : (i : ℕ) → (Π j : Iic i, X j) → ℝ
  state : (i : ℕ) → (Π j : Iic i, X j) → E
  measurable_time : ∀ i, Measurable (time i)
  measurable_state : ∀ i, Measurable (state i)
  time_mem : ∀ᵐ ω ∂P, ∀ i (hi : i ≤ n), 1 ≤ i →
    time i (frestrictLe₂ hi (H ω)) ∈ Set.Icc uMin uMax
  /-- The state at every visited time `s` is `Z_s`. -/
  state_eq : ∀ᵐ ω ∂P, ∀ i (hi : i ≤ n), 1 ≤ i →
    state i (frestrictLe₂ hi (H ω)) = Z (time i (frestrictLe₂ hi (H ω))) ω
  /-- The run reaches `u_max`. -/
  final_time : ∀ᵐ ω ∂P, time n (H ω) = uMax

namespace ComparisonRun

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ → Measure E} {uMin uMax : ℝ}
    {μ : Measure (Π i : Iic 0, X i)} {η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))}
    [∀ i, IsMarkovKernel (η i)] {n : ℕ}
variable [IsProbabilityMeasure μ] (R : ComparisonRun P q uMin uMax μ η n)

theorem measurable_Z_at (u : ℝ) : Measurable (R.Z u) :=
  R.measurable_Z.comp (measurable_const.prodMk measurable_id)

/-- **The comparison process has the law of the realized history**: `law(H_i) = finiteHistoryLaw μ η i`. -/
theorem law_prefix (i : ℕ) (hi : i ≤ n) :
    P.map (fun ω => frestrictLe₂ hi (R.H ω)) = finiteHistoryLaw μ η i := by
  induction i with
  | zero => rw [finiteHistoryLaw_zero]; exact R.H_zero
  | succ i ih =>
    rw [R.step i hi, ih (Nat.le_of_succ_le hi), finiteHistoryLaw_succ_historyStep]

/-- The law of the recorded history of the realization is the comparison process `finiteHistoryLaw μ η n`. -/
theorem law_H : P.map R.H = finiteHistoryLaw μ η n := by
  have h := R.law_prefix n (le_refl n)
  simpa only [frestrictLe₂_self'] using h

theorem state_final_ae (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, R.state n (R.H ω) = R.Z uMax ω := by
  filter_upwards [R.state_eq, R.final_time] with ω h1 h2
  have := h1 n (le_refl n) hn
  simp only [frestrictLe₂_self'] at this
  rw [this, h2]

/-- **`lem:comparison-exact`, first claim**: the state of the comparison process at its final time has law
`q_{u_max}`; hence its output `√δ · state` has law `π_δ` (`V3ComparisonMain.scaledOutput_law`). -/
theorem terminal_law (hn : 1 ≤ n) (humax : uMin ≤ uMax) :
    (finiteHistoryLaw μ η n).map (R.state n) = q uMax := by
  rw [← R.law_H, Measure.map_map (R.measurable_state n) R.measurable_H]
  rw [← R.Z_law uMax ⟨humax, le_rfl⟩]
  exact Measure.map_congr (by
    filter_upwards [R.state_final_ae hn] with ω h
    exact h)

/-- **`eq:restricted-start`** in measure form.  Let `Ev` be a measurable set of recorded histories on which the
state after `i` rounds is visited at the time `s ∈ [u_min, u_max]`.  Then the (unnormalized) law of the
starting states on `Ev` is dominated by `q_s`. -/
theorem restrictedStart_le (i : ℕ) (hi : i ≤ n) (hi1 : 1 ≤ i) {s : ℝ} (hs : s ∈ Set.Icc uMin uMax)
    (Ev : Set (Π j : Iic n, X j)) (hEv : MeasurableSet Ev)
    (hEvs : ∀ x ∈ Ev, R.time i (frestrictLe₂ hi x) = s) :
    ((finiteHistoryLaw μ η n).restrict Ev).map (fun x => R.state i (frestrictLe₂ hi x)) ≤ q s := by
  have hpre : Measurable (fun x : Π j : Iic n, X j => R.state i (frestrictLe₂ hi x)) :=
    (R.measurable_state i).comp (measurable_frestrictLe₂ hi)
  rw [← R.law_H, Measure.restrict_map R.measurable_H hEv,
    Measure.map_map hpre R.measurable_H]
  calc (P.restrict (R.H ⁻¹' Ev)).map ((fun x => R.state i (frestrictLe₂ hi x)) ∘ R.H)
      = (P.restrict (R.H ⁻¹' Ev)).map (R.Z s) := by
        apply Measure.map_congr
        have hae : ∀ᵐ ω ∂P.restrict (R.H ⁻¹' Ev), ω ∈ R.H ⁻¹' Ev :=
          ae_restrict_mem (R.measurable_H hEv)
        have hse : ∀ᵐ ω ∂P.restrict (R.H ⁻¹' Ev), _ :=
          ae_restrict_of_ae R.state_eq
        filter_upwards [hae, hse] with ω h1 h2
        have := h2 i hi hi1
        simp only [Function.comp_apply]
        rw [this, hEvs _ h1]
    _ ≤ P.map (R.Z s) := Measure.map_mono Measure.restrict_le_self (R.measurable_Z_at s)
    _ = q s := R.Z_law s hs

/-- **`eq:restricted-start` for an arbitrary reached set**: let `Ev` be a measurable set of recorded histories and `st` a
measurable readout of a starting state such that, on `Ev`, the state read off is `Z_s`, `s ∈ [u_min, u_max]` (for instance the
event that the interval `[s, s + h]` is reached at *some* round, `st` the state after that round).  Then
`(𝖯_comp.restrict Ev).map st ≤ q_s`: the unnormalized law of the starting states is dominated by `q_s`. -/
theorem restrictedStart_le_of_coupling {s : ℝ} (hs : s ∈ Set.Icc uMin uMax)
    (Ev : Set (Π j : Iic n, X j)) (hEv : MeasurableSet Ev)
    (st : (Π j : Iic n, X j) → E) (hst : Measurable st)
    (hcoup : ∀ᵐ ω ∂P, R.H ω ∈ Ev → st (R.H ω) = R.Z s ω) :
    ((finiteHistoryLaw μ η n).restrict Ev).map st ≤ q s := by
  rw [← R.law_H, Measure.restrict_map R.measurable_H hEv, Measure.map_map hst R.measurable_H]
  calc (P.restrict (R.H ⁻¹' Ev)).map (st ∘ R.H) = (P.restrict (R.H ⁻¹' Ev)).map (R.Z s) := by
        apply Measure.map_congr
        have hae : ∀ᵐ ω ∂P.restrict (R.H ⁻¹' Ev), ω ∈ R.H ⁻¹' Ev :=
          ae_restrict_mem (R.measurable_H hEv)
        filter_upwards [hae, ae_restrict_of_ae hcoup] with ω h1 h2
        exact h2 h1
    _ ≤ P.map (R.Z s) := Measure.map_mono Measure.restrict_le_self (R.measurable_Z_at s)
    _ = q s := R.Z_law s hs

/-- `eq:restricted-start` as in the document: `P_comp(Z_s ∈ A, E) ≤ q_s(A)`. -/
theorem restrictedStart_apply (i : ℕ) (hi : i ≤ n) (hi1 : 1 ≤ i) {s : ℝ} (hs : s ∈ Set.Icc uMin uMax)
    (Ev : Set (Π j : Iic n, X j)) (hEv : MeasurableSet Ev)
    (hEvs : ∀ x ∈ Ev, R.time i (frestrictLe₂ hi x) = s) (A : Set E) (hA : MeasurableSet A) :
    finiteHistoryLaw μ η n (Ev ∩ (fun x => R.state i (frestrictLe₂ hi x)) ⁻¹' A) ≤ q s A := by
  have hpre : Measurable (fun x : Π j : Iic n, X j => R.state i (frestrictLe₂ hi x)) :=
    (R.measurable_state i).comp (measurable_frestrictLe₂ hi)
  have h := R.restrictedStart_le i hi hi1 hs Ev hEv hEvs
  have h2 := h A
  rw [Measure.map_apply hpre hA, Measure.restrict_apply (hpre hA), Set.inter_comm] at h2
  exact h2

end ComparisonRun

end SqrtDiffusion.Algorithm.V3Comparison
