import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAsmExc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireInduction
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireUnion
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomShift

/-!
# End-to-end assembly: the exceptional events of the executed direct coarse step

Manuscript: `predictor_approximate_scores.tex`, "Exceptional events" and "Prescribed score error bounds" before
`prop:predictor-certificate`.  Plan, statement and hypothesis structure: `docs/implementation/T5-assembly.md`.

For the actual program (`dirApproxCoarseProgram`, the virtual chain `DirApproxProgVirtual`) and its history space
`Omega = E × DirApproxFlat P ι` this file defines, for every slot `σ`:

* `dirAsmLoc σ`, `dirAsmScore σ`, `dirAsmSide σ = dirAsmLoc σ ∩ dirAsmScore σ`: the localization and prescribed
  score error side conditions (the `3/16` family `dirDomSide` at the test slots, the node side conditions
  `dirWireNodeSideSet`, the validation node score conditions);
* `dirAsmBad σ`: the decision at `σ` is "accept" while the conclusion `dirWireConclusion` of `σ` fails;
* `dirAsmGood`: before the first exception (`AsmGood`); `dirAsmRetained σ`: reached with no earlier exception;
* `dirAsmFlag σ`: the false acceptance event of `σ` (`dirWireFlag` with the side family `dirAsmSide`).

Adapters (mismatch 1 of the plan): `dirAsmSide_subset_wire` (the `3/16` side family is contained in the `1/32` family of
`dirWireSide`, so the existing union bounds apply: `dirAsm_union_flag_le`), `dirAsm_not_good_exc` (first-exception
decomposition for the program).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Defs

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (km : DirPropConsts) (kmix : DirPropMixedConsts) (kn kv : DirWireNodeConsts) (Kloc : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

/-- **The nominal point of the validation node `(i, j)`**: the stored candidate `Z^{[K_Pic]}` at the validation
time (it reads the starting test and all Picard rounds). -/
def dirAsmValNominal (q : Ω) (i : Fin P.J) (j : Fin (P.Nval + 1)) : EuclideanSpace ℝ ι :=
  dirApproxValPoint hJ hNv s h q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
    (dirApproxVStoredBefore P hJ s h score q.1 (dirApproxToSeeds q.2) P.K) i j

/-- **Localization side condition of slot `σ`**: the exponential moment bound at the nominal point of `σ`
(exponent `3/16` and level `K'` at the starting, Euler and auxiliary points, so that `lem:shift` returns the exponent
`1/32` at the exact points; exponent `c_n` at a Picard node; the source moment conditions at the mixed-time slot; no
condition at a validation node, where it is derived from `T_{K_Pic}`). -/
def dirAsmLoc : DirApproxSlot P → Set Ω
  | .startCov => {q | PosteriorExpMoment prior s q.1 domExponent Kloc}
  | .eulerCov => {q | PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) domExponent Kloc}
  | .mixed => dirPropMixedLoc prior P s h score kmix
  | .node k i j => {q | PosteriorExpMoment prior (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k i j) kn.c kn.K}
  | .auxCov kk p => {q | PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) kk p) domExponent Kloc}
  | .validation _ _ => univ

/-- **Prescribed score error side condition of slot `σ`** (`eq:prescribed-score-error`, the statistic condition at the
mixed-time slot). -/
def dirAsmScore : DirApproxSlot P → Set Ω
  | .startCov => {q | DirPropMomScore prior P km (Oracle.normalizedField score) s q.1 (q.2 .startCov)}
  | .eulerCov => {q | DirPropMomScore prior P km (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) (q.2 .eulerCov)}
  | .mixed => dirPropMixedScore prior P s h score kmix
  | .node k i j => {q | DirWireNodeScore prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
      (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k i j) (q.2 (.node k i j))}
  | .auxCov kk p => {q | DirPropMomScore prior P km (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) kk p) (q.2 (.auxCov kk p))}
  | .validation i j => {q | DirWireNodeScore prior P kv (Oracle.normalizedField score) (dirApproxValNode hNv s h i j)
      (dirAsmValNominal P hJ hNv s h score q i j) (q.2 (.validation i j))}

/-- The side conditions of slot `σ`. -/
def dirAsmSide (σ : DirApproxSlot P) : Set Ω :=
  dirAsmLoc prior P hJ s h score kmix kn Kloc σ ∩ dirAsmScore prior P hJ hNv s h score km kmix kn kv σ

/-- **False decision at slot `σ`**: the decision is "accept" and the conclusion `dirWireConclusion` fails. -/
def dirAsmBad (Ec j0 : ℝ) (σ : DirApproxSlot P) : Set Ω :=
  dirApproxDecisionSet P hJ s h score σ ∩ (dirWireConclSet prior P hJ s h score kn Ec j0 σ)ᶜ

/-- **Before the first exception**: every reached slot satisfies its side conditions and is not a false decision. -/
def dirAsmGood (Ec j0 : ℝ) : Set Ω :=
  AsmGood (dirApproxReach P hJ s h score) (dirAsmSide prior P hJ hNv s h score km kmix kn kv Kloc)
    (dirAsmBad prior P hJ s h score kn Ec j0)

/-- **Reached with no earlier exception.** -/
def dirAsmRetained (Ec j0 : ℝ) (σ : DirApproxSlot P) : Set Ω :=
  AsmRetained (dirApproxReach P hJ s h score) (dirAsmSide prior P hJ hNv s h score km kmix kn kv Kloc)
    (dirAsmBad prior P hJ s h score kn Ec j0) σ

/-- **The false acceptance event of slot `σ`** (`dirWireFlag` with the side family `dirAsmSide`). -/
def dirAsmFlag (Ec j0 : ℝ) (σ : DirApproxSlot P) : Set Ω :=
  dirWireFlag prior P hJ s h score kn Ec j0 (dirAsmSide prior P hJ hNv s h score km kmix kn kv Kloc) σ

variable {prior P hJ hNv s h score km kmix kn kv Kloc}

theorem dirApproxReach_mono (u t : DirApproxSlot P) (hut : u < t) :
    dirApproxReach P hJ s h score t ⊆ dirApproxReach P hJ s h score u := by
  intro q hq τ hτ
  exact hq τ (lt_trans hτ hut)

theorem dirAsmFlag_eq (Ec j0 : ℝ) (σ : DirApproxSlot P) :
    dirAsmFlag prior P hJ hNv s h score km kmix kn kv Kloc Ec j0 σ =
      dirAsmSide prior P hJ hNv s h score km kmix kn kv Kloc σ ∩
        dirAsmBad prior P hJ s h score kn Ec j0 σ := by
  ext q
  simp only [dirAsmFlag, dirWireFlag, dirAsmBad, mem_inter_iff]
  tauto

/-- **Adapter (mismatch 1): the `3/16` side family is contained in the `1/32` family of `dirWireSide`.**  The
exponential moment bound at exponent `3/16` and level `K' ≤ km.K` implies the bound at `(1/32, km.K)`
(`PosteriorExpMoment.mono`, `.mono_budget`); at the mixed-time, node and validation slots the families agree or the
latter is `univ`.  Hence every guarantee proved for `dirWireSide` (`dirWire_rounds_tested`,
`dirWire_union_flag_le_mixed`) applies on the histories of `dirAsmSide`. -/
theorem dirAsmSide_subset_wire (hK : Kloc ≤ km.K) (σ : DirApproxSlot P) :
    dirAsmSide prior P hJ hNv s h score km kmix kn kv Kloc σ ⊆
      dirWireSide prior P hJ s h score km kn (dirPropMixedSide prior P s h score kmix) σ := by
  cases σ with
  | startCov =>
    rintro q ⟨hl, hs⟩
    exact ⟨(hl.mono (by unfold domExponent; norm_num)).mono_budget hK, hs⟩
  | eulerCov =>
    rintro q ⟨hl, hs⟩
    exact ⟨(hl.mono (by unfold domExponent; norm_num)).mono_budget hK, hs⟩
  | mixed => exact fun q hq => hq
  | node k i j => exact fun q hq => hq
  | auxCov kk p =>
    rintro q ⟨hl, hs⟩
    exact ⟨(hl.mono (by unfold domExponent; norm_num)).mono_budget hK, hs⟩
  | validation i j => exact fun q _ => mem_univ q

/-- The false acceptance events of `dirAsmSide` are contained in those of `dirWireSide`. -/
theorem dirAsmFlag_subset_wire (hK : Kloc ≤ km.K) (Ec j0 : ℝ) (σ : DirApproxSlot P) :
    dirAsmFlag prior P hJ hNv s h score km kmix kn kv Kloc Ec j0 σ ⊆
      dirWireFlag prior P hJ s h score kn Ec j0
        (dirWireSide prior P hJ s h score km kn (dirPropMixedSide prior P s h score kmix)) σ :=
  dirDom_wireFlag_mono prior P hJ s h score kn Ec j0 (fun τ => dirAsmSide_subset_wire hK τ) σ

include hJ in
/-- **Item 0': the union bound over the false acceptance events** (hence over "the accepted tests fail their
conclusion while the side conditions hold"): at most `μ(univ) · ∑_σ budget σ`, with the budgets of the second
moment stages (`dirPropMomBudget`), of the mixed-time stage (`e^{-p}`), of the Picard nodes (`2 κ^{-p}`) and `0` at
the validation nodes.  From `dirWire_union_flag_le_mixed`, monotone in the side family. -/
theorem dirAsm_union_flag_le (hG : DirPropMomGuards P km) (hGn : DirWireNodeGuards P kn)
    (hGm : DirPropMixedGuards P kmix h) (Ec j0 : ℝ)
    (hj0 : P.κmix * P.ℓmix + Real.exp 1 * Tests.mixedTimeSourceBudget h kmix.p kmix.c0 kmix.C0 kmix.rate kmix.D
      kmix.Lcov + kmix.ηmix ≤ j0)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hEc : Tests.approxMomProbeOffset P.a km.p (1 / 32) km.R km.cCov P.L km.κp +
      Tests.approxMomProbeSlope P.a km.p (1 / 32) km.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (hK : Kloc ≤ km.K) (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxSeedLaw P ι))
        (⋃ σ, dirApproxReach P hJ s h score σ ∩
          dirAsmFlag prior P hJ hNv s h score km kmix kn kv Kloc Ec j0 σ) ≤
      μ univ * ∑ σ, dirWireStageBudget P km kn (dirPropMixedBudget kmix) σ := by
  refine le_trans (measure_mono (iUnion_mono fun σ => inter_subset_inter_right _
    (dirAsmFlag_subset_wire hK Ec j0 σ))) ?_
  have hmD : ApproxAsmDependsThrough (.mixed : DirApproxSlot P) (dirPropMixedSide prior P s h score kmix) := by
    intro z f f' hff
    have hcache := dirProp_cache_congr_before s score z (σ := (.mixed : DirApproxSlot P)) (by nofun)
      (f := f) (f' := f') (fun u hu => hff u hu.le)
    have hg : f .mixed = f' .mixed := hff _ le_rfl
    simp only [dirPropMixedSide, dirPropMixedLoc, dirPropMixedScore, mem_inter_iff, mem_ofPred_eq, hcache, hg]
  exact dirWire_union_flag_le_mixed (prior := prior) (km := km) (kn := kn) hJ s h score Ec j0 hG hGn hscore hh h3 hEc
    μ (measurableSet_dirPropMixedSide prior s h score hscore) hmD (dirPropMixedBudget kmix)
    (fun q => dirProp_slice_mixed prior hJ s h score km Ec j0 hGm hj0 q)

/-- **First-exception decomposition for the program.**  A history that is not before the first exception is
retained at a slot where it violates the localization, or the score conditions (localization holding), or is a
false acceptance (side conditions holding). -/
theorem dirAsm_not_good_exc (Ec j0 : ℝ) {q : Ω}
    (hq : q ∉ dirAsmGood prior P hJ hNv s h score km kmix kn kv Kloc Ec j0) :
    ∃ σ, q ∈ dirAsmRetained prior P hJ hNv s h score km kmix kn kv Kloc Ec j0 σ ∧
      (q ∉ dirAsmLoc prior P hJ s h score kmix kn Kloc σ ∨
        (q ∈ dirAsmLoc prior P hJ s h score kmix kn Kloc σ ∧
          q ∉ dirAsmScore prior P hJ hNv s h score km kmix kn kv σ) ∨
        q ∈ dirAsmFlag prior P hJ hNv s h score km kmix kn kv Kloc Ec j0 σ) := by
  obtain ⟨σ, hσ, hc⟩ := asm_not_good (fun u t hut => dirApproxReach_mono u t hut) hq
  refine ⟨σ, hσ, ?_⟩
  by_cases hl : q ∈ dirAsmLoc prior P hJ s h score kmix kn Kloc σ
  · by_cases hs : q ∈ dirAsmScore prior P hJ hNv s h score km kmix kn kv σ
    · rcases hc with hc | hc
      · exact absurd ⟨hl, hs⟩ hc
      · have hfl : q ∈ dirAsmFlag prior P hJ hNv s h score km kmix kn kv Kloc Ec j0 σ := by
          rw [dirAsmFlag_eq]
          exact ⟨⟨hl, hs⟩, hc⟩
        exact Or.inr (Or.inr hfl)
    · exact Or.inr (Or.inl ⟨hl, hs⟩)
  · exact Or.inl hl

end Defs

end SqrtDiffusion.Algorithm.DirectApprox
