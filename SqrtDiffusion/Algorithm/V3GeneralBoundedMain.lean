import SqrtDiffusion.Algorithm.V3GeneralBoundedDrift
import SqrtDiffusion.Algorithm.V3GeneralPhysical
import SqrtDiffusion.Simulation.NestedOneCoinPrescribedBudget

/-!
# `thm:bounded-drift` for damping `α ≥ 0`, mean path `γ` and a bounded Borel field `f`

See `docs/implementation/V3-general.md` for the statement against the document.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion

theorem bdClock_pos {α h : ℝ} (hα : 0 ≤ α) (hh : 0 < h) : 0 < bdClock α h := by
  rcases hα.eq_or_lt with h0 | h0
  · subst h0; simpa [bdClock] using hh
  · simpa [bdClock, h0.ne'] using correctorClock_pos h0 hh

/-- The clock of the reduction is at most `h e^{2αh}`: the dimensionless drift budget
`β² σ(h)/η` is at most `e^{2αh}` times `β² h/η`. -/
theorem bdClock_le_mul_exp {α h : ℝ} (hα : 0 ≤ α) :
    bdClock α h ≤ h * Real.exp (2 * α * h) := by
  rcases hα.eq_or_lt with h0 | h0
  · subst h0; simp [bdClock]
  · simp only [bdClock, h0.ne', ↓reduceIte, correctorClock]
    rw [div_le_iff₀ (by positivity)]
    have h1 := Real.add_one_le_exp (-(2 * α * h))
    have h2 : Real.exp (-(2 * α * h)) * Real.exp (2 * α * h) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (2 * α * h) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]

theorem genTilt_congr {ι H : Type*} [Fintype ι] [MeasurableSpace H] (eta Hc R : ℝ)
    (D₁ D₂ : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hD : D₁ = D₂)
    (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
    (hm₁ : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D₁ p.1.1 p.1.2 p.2))
    (hm₂ : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D₂ p.1.1 p.1.2 p.2))
    (hb₁ : ∀ l u x, ‖D₁ l u x‖ ≤ R) (hb₂ : ∀ l u x, ‖D₂ l u x‖ ≤ R)
    (μ : Measure H) [IsProbabilityMeasure μ] :
    genTilt eta Hc R D₁ hHc hR hm₁ hb₁ μ = genTilt eta Hc R D₂ hHc hR hm₂ hb₂ μ := by
  subst hD; rfl

theorem tv_congr {Ω : Type*} [MeasurableSpace Ω] (P P' S S' : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure S] [IsProbabilityMeasure S'] (h : P = P')
    (h' : S = S') : totalVariationDistance P S = totalVariationDistance P' S' := by
  subst h h'; rfl

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The physical endpoint `X_h = γ(h) + e^{-αh} Y`, from the Brownian-level endpoint `Y`. -/
def physEndpoint (α h : ℝ) (γ : H → ℝ → E) (p : (H × ℝ) × E) : H × E :=
  (p.1.1, γ p.1.1 h + Real.exp (-α * h) • p.2)

theorem measurable_physEndpoint (α h : ℝ) (γ : H → ℝ → E)
    (hγm : Measurable (fun p : H × ℝ => γ p.1 p.2)) : Measurable (physEndpoint α h γ) := by
  unfold physEndpoint
  exact (measurable_fst.comp measurable_fst).prodMk
    ((hγm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).add
      (measurable_snd.const_smul (Real.exp (-α * h))))

/-- **Bounded perturbation of a damped Gaussian reference** (`thm:bounded-drift`, in the
clock-reduced formulation; see the documentation for the differences with the document).

Data: damping `α ≥ 0`, strength `η > 0`, horizon `h > 0`, mean path `γ`, a Borel field `f`
bounded by `β` on `[0,h]`, a label law `μ`.  The reduced drift `D̃ = reducedDrift α h γ f` is
realized by programs `drift l σ y` that make exactly one oracle evaluation each (`hcall`) and
return `D̃ l σ y` (`hreal`).  With `Hc = bdClock α h`, `p, k, M` the document's parameters with
`r̃ = β² Hc/η`, the physical endpoint law `P` of the Girsanov tilt and the law `S` of the sampler
(the one-coin subdivision of `[0,Hc]` into `k` intervals, returned to physical coordinates) satisfy
`P ≪ S`, `log ∫ (dP/dS)² dS ≤ ε²`, `TV(P,S) ≤ ε`; every execution makes at most
`(C+1)p + C(C+1) r̃ p²` oracle evaluations. -/
theorem bounded_drift_general (α η h β Hc : ℝ) (hα : 0 ≤ α) (hη : 0 < η) (hh : 0 < h)
    (hβ : 0 ≤ β) (hclock : bdClock α h = Hc)
    (γ : H → ℝ → E) (f : H → ℝ → E → E)
    (hγm : Measurable (fun p : H × ℝ => γ p.1 p.2))
    (hfm : Measurable (fun p : (H × ℝ) × E => f p.1.1 p.1.2 p.2))
    (hfb : ∀ l τ x, τ ∈ Icc 0 h → ‖f l τ x‖ ≤ β)
    (score : ℝ → E → E) (drift : H → ℝ → E → ScoreProgram (Fin d) E)
    (hreal : ∀ l σ y, (run score (drift l σ y)).1 = reducedDrift α h γ f l σ y)
    (hcall : ∀ l, ∀ σ ∈ Icc (0 : ℝ) Hc, ∀ y, ExactCalls 1 (drift l σ y))
    (μ : Measure H) [IsProbabilityMeasure μ]
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1 / 4) :
    have hHc : 0 ≤ Hc := hclock ▸ bdClock_nonneg hα hh.le
    let p := sourceMomentOrder C β η Hc ε
    let k := subdivisionCount C β η Hc p
    let M := truncationDepth C p
    let D := reducedDrift α h γ f
    let hDm := measurable_reducedDrift α h γ f hγm hfm
    let hDb := norm_reducedDrift_le hα hβ γ f hfb
    let : IsProbabilityMeasure (genTilt η Hc β D hHc hβ hDm hDb μ) :=
      isProbabilityMeasure_genTilt η Hc β D hHc hβ hDm hDb μ
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let P := (genTilt η Hc β D hHc hβ hDm hDb μ).map
      (fun ω : H × VectorPath 0 Hc (Fin d) =>
        (ω.1, γ ω.1 h + Real.exp (-α * h) • (Real.sqrt (2 * η) • ω.2 ⟨Hc, hHc, le_rfl⟩)))
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      physEndpoint α h γ ((v.1, Hc),
        (run score (executeSubdivisionOracle d M k (drift v.1) η (Hc / (k : ℝ)) 0 0 v.2)).1.1))
    ∃ _ : IsProbabilityMeasure S,
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal) ^ 2) S ∧
      Real.log (∫ a, ((P.rnDeriv S a).toReal) ^ 2 ∂S) ≤ ε ^ 2 ∧
      totalVariationDistance P S ≤ ε ∧
      (∀ l (q : PrescribedSeeds d C β η Hc p),
        ((run score (prescribedSubdivisionOracle d (drift l) C β η Hc p 0 q)).2.length : ℝ) ≤
          (C + 1) * p + C * (C + 1) * (β ^ 2 * Hc / η) * p ^ 2) := by
  intro hHc p k M D hDm hDb _ _ P S
  have hT : 0 < Hc := hclock ▸ bdClock_pos hα hh
  let lam : H → ℝ → E → E := fun l u y => (run score (drift l u y)).1
  have hlam : lam = D := funext fun l => funext fun u => funext fun y => hreal l u y
  have hDm' : Measurable (fun p : (H × ℝ) × E => (run score (drift p.1.1 p.1.2 p.2)).1) := by
    have : (fun p : (H × ℝ) × E => (run score (drift p.1.1 p.1.2 p.2)).1) =
        (fun p : (H × ℝ) × E => D p.1.1 p.1.2 p.2) := funext fun p => hreal _ _ _
    rw [this]; exact hDm
  have hDb' : ∀ l u x, ‖(run score (drift l u x)).1‖ ≤ β := by
    intro l u x; rw [hreal]; exact hDb l u x
  have hG2 := bounded_drift_general_renyi_oracle η Hc β score drift hDm' hDb' hη hHc μ C Hc ε hC
    hT le_rfl hε hεhi
  dsimp only at hG2
  have hΨ : Measurable (fun v : H × VectorPath 0 Hc (Fin d) =>
      ((v.1, Hc), Real.sqrt (2 * η) • v.2 ⟨Hc, hHc, le_rfl⟩)) :=
    (measurable_fst.prodMk measurable_const).prodMk
      (((ContinuousMap.measurable_eval (⟨Hc, hHc, le_rfl⟩ : Icc 0 Hc)).comp measurable_snd).const_smul (Real.sqrt (2 * η)))
  have hΦ := measurable_physEndpoint α h γ hγm
  have hbound := bound_nonneg lam hDb'
  have hcongr := genTilt_congr η Hc β lam D hlam hHc hbound hDm' hDm hDb' hDb μ
  have hPeq : P = Measure.map (physEndpoint α h γ) (Measure.map (fun v : H × VectorPath 0 Hc (Fin d) =>
      ((v.1, Hc), Real.sqrt (2 * η) • v.2 ⟨Hc, hHc, le_rfl⟩))
      (genTilt η Hc β lam hHc hbound hDm' hDb' μ)) := by
    rw [Measure.map_map hΦ hΨ, hcongr]
    rfl
  have hSG := measurable_oracleSubdivisionOutput η score drift hDm' M k Hc
  have hSeq : S = Measure.map (physEndpoint α h γ) (Measure.map (fun v : H × (Fin k → Seed d M) =>
      ((v.1, Hc), (run score (executeSubdivisionOracle d M k (drift v.1) η (Hc / (k : ℝ)) 0 0
        v.2)).1.1)) (μ.prod (subdivisionSeedLaw d M k))) := by
    rw [Measure.map_map hΦ hSG]
    rfl
  obtain ⟨hac, hint, hlog, htv⟩ := hG2
  have hPGprob : IsProbabilityMeasure (Measure.map (fun v : H × VectorPath 0 Hc (Fin d) =>
      ((v.1, Hc), Real.sqrt (2 * η) • v.2 ⟨Hc, hHc, le_rfl⟩))
      (genTilt η Hc β lam hHc hbound hDm' hDb' μ)) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr
      (isProbabilityMeasure_genTilt η Hc β lam hHc hbound hDm' hDb' μ)
  have hSGprob : IsProbabilityMeasure (Measure.map (fun v : H × (Fin k → Seed d M) =>
      ((v.1, Hc), (run score (executeSubdivisionOracle d M k (drift v.1) η (Hc / (k : ℝ)) 0 0
        v.2)).1.1)) (μ.prod (subdivisionSeedLaw d M k))) :=
    (Measure.isProbabilityMeasure_map_iff hSG.aemeasurable).mpr inferInstance
  have hm := renyi_map_le _ _ hac (physEndpoint α h γ) hΦ hint
  have hSprob : IsProbabilityMeasure S := by
    rw [hSeq]; exact (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hSGprob
  have hPprob : IsProbabilityMeasure P := by
    rw [hPeq]; exact (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hPGprob
  refine ⟨hSprob, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPeq, hSeq]; exact hm.1
  · rw [hPeq, hSeq]; exact hm.2.1
  · rw [hPeq, hSeq]; exact hm.2.2.trans hlog
  · have := (totalVariationDistance_map_le _ _ (physEndpoint α h γ) hΦ).trans htv
    rw [tv_congr P _ S _ hPeq hSeq]; exact this
  · intro l q
    exact source_prescribed_calls_bound d (drift l) score C β η Hc ε 0 q hC hη hT hε hεhi (hcall l)

section Weak
variable {ι H' : Type*} [Fintype ι] [MeasurableSpace H']

/-- **Weak solution, damping `α > 0`.**  Under the tilt `redTilt` of the reduced drift (the
tilt of `theorem bounded_drift_general` with `Hc = correctorClock α h`), the physical state
`X = physState` satisfies, for every raw path,
`X_t = γ(0) + √(2η) B_t + ∫_0^t [γ' - α (X - γ) + f(u, X_u)] du`, the physical noise `B` is a
Brownian motion independent of the label, `X_0 = γ(0)` almost surely, and the physical endpoint
law used in `bounded_drift_general` is the law of `(label, X_h)`. -/
theorem bounded_drift_weak_solution_pos {α h β η : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hη : 0 < η) {γ γ' : H' → ℝ → EuclideanSpace ℝ ι}
    {f : H' → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hγm : Measurable (fun p : H' × ℝ => γ p.1 p.2))
    (hfm : Measurable (fun p : (H' × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
    (hfb : ∀ l τ x, τ ∈ Icc 0 h → ‖f l τ x‖ ≤ β)
    (hγ' : ∀ l, LocallyIntegrable (γ' l) volume)
    (hγint : ∀ l t, γ l t = γ l 0 + ∫ u in 0..t, γ' l u)
    (μ : Measure H') [IsProbabilityMeasure μ] :
    (Measure.map (fun ω => (ω.1, physNoise hα hβ hh hγm hfm hfb η ω))
        (redTilt hα hβ hh hγm hfm hfb η μ) = μ.prod (vectorPathLaw hh ι)) ∧
    (∀ (ω : H' × VectorPath 0 (correctorClock α h) ι) (t : Icc 0 h),
      physState (η := η) hα hh γ ω t = γ ω.1 0 +
        Real.sqrt (2 * η) • physNoise hα hβ hh hγm hfm hfb η ω t +
        ∫ u in 0..(t : ℝ), physDrift α γ γ' f ω.1 u (physState (η := η) hα hh γ ω u)) ∧
    (∀ᵐ ω ∂(redTilt hα hβ hh hγm hfm hfb η μ), physState (η := η) hα hh γ ω 0 = γ ω.1 0) ∧
    (Measure.map (fun ω : H' × VectorPath 0 (correctorClock α h) ι =>
        (ω.1, γ ω.1 h + Real.exp (-α * h) • (Real.sqrt (2 * η) •
          ω.2 ⟨correctorClock α h, correctorClock_nonneg hα hh, le_rfl⟩)))
        (redTilt hα hβ hh hγm hfm hfb η μ) =
      Measure.map (fun ω => (ω.1, physState (η := η) hα hh γ ω h))
        (redTilt hα hβ hh hγm hfm hfb η μ)) := by
  refine ⟨physNoise_joint_label_law hα hβ hh hγm hfm hfb η μ,
    fun ω t => physState_integralEquation hα hβ hh hγm hfm hfb η hη hγ' hγint ω t,
    physState_initial_ae hα hβ hh hγm hfm hfb η μ, ?_⟩
  congr 1
  funext ω
  have hmem : h ∈ Icc 0 h := ⟨hh, le_rfl⟩
  have hn : physicalClockNode hα hh h =
      ⟨correctorClock α h, correctorClock_nonneg hα hh, le_rfl⟩ := by
    apply Subtype.ext
    simp only [physicalClockNode, projIcc_of_mem hh hmem]
  simp only [physState, hn]

/-- **Weak solution, damping `α = 0`** (Brownian reference with arbitrary mean path `γ`):
the same statement with the tilt `redTilt0` on the Brownian horizon `h` and `X = physState0`. -/
theorem bounded_drift_weak_solution_zero {h β η : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hη : 0 < η) {γ γ' : H' → ℝ → EuclideanSpace ℝ ι}
    {f : H' → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hγm : Measurable (fun p : H' × ℝ => γ p.1 p.2))
    (hfm : Measurable (fun p : (H' × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
    (hfb : ∀ l τ x, τ ∈ Icc 0 h → ‖f l τ x‖ ≤ β)
    (hγ' : ∀ l, LocallyIntegrable (γ' l) volume)
    (hγint : ∀ l t, γ l t = γ l 0 + ∫ u in 0..t, γ' l u)
    (μ : Measure H') [IsProbabilityMeasure μ] :
    (Measure.map (fun ω => (ω.1, redNoise0 hβ hh hγm hfm hfb η ω))
        (redTilt0 hβ hh hγm hfm hfb η μ) = μ.prod (vectorPathLaw hh ι)) ∧
    (∀ (ω : H' × VectorPath 0 h ι) (t : Icc 0 h),
      physState0 (γ := γ) hh η ω t = γ ω.1 0 +
        Real.sqrt (2 * η) • redNoise0 hβ hh hγm hfm hfb η ω t +
        ∫ u in 0..(t : ℝ), physDrift 0 γ γ' f ω.1 u (physState0 (γ := γ) hh η ω u)) ∧
    (∀ᵐ ω ∂(redTilt0 hβ hh hγm hfm hfb η μ), physState0 (γ := γ) hh η ω 0 = γ ω.1 0) ∧
    (Measure.map (fun ω : H' × VectorPath 0 h ι =>
        (ω.1, γ ω.1 h + Real.exp (-0 * h) • (Real.sqrt (2 * η) • ω.2 ⟨h, hh, le_rfl⟩)))
        (redTilt0 hβ hh hγm hfm hfb η μ) =
      Measure.map (fun ω => (ω.1, physState0 (γ := γ) hh η ω h))
        (redTilt0 hβ hh hγm hfm hfb η μ)) := by
  refine ⟨redNoise0_joint_label_law hβ hh hγm hfm hfb η μ,
    fun ω t => physState0_integralEquation hβ hh hγm hfm hfb η hη hγ' hγint ω t,
    physState0_initial_ae hβ hh hγm hfm hfb η μ, ?_⟩
  congr 1
  funext ω
  simp [physState0]

end Weak

end SqrtDiffusion.Algorithm.V3General
