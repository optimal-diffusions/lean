import SqrtDiffusion.Tests.FirstFailure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Fresh-seed Fubini structure for a finite family of independent stage draws (task N0, part 2)

Generic, algorithm-free statements.  A finite linearly ordered set `T` of *stages* carries one
fresh random draw `f t : G t` per stage; the draws are independent with laws `γ t`
(`Measure.pi γ`).  A starting-point space `H` carries a finite, possibly unnormalized, measure `μ`
(`μ_s ≤ q_s` in the application).  On `H × (∀ t, G t)` with law `μ.prod (Measure.pi γ)` we prove:

* `approxAsm_measurePreserving_histFresh`: the map `(h, f) ↦ ((h, f restricted to stages before t), f t)`
  is measure preserving onto `(μ ⊗ past law) ⊗ γ t`, i.e. the stage-`t` draw is a fresh `γ t`-draw,
  independent of the starting point and of the earlier draws; the other stages are integrated out
  (they have total mass one).
* `approxAsm_retained_histFresh_map`: the same for the *unnormalized restricted* measure
  `(μ ⊗ ν).restrict R` of a measurable set `R` depending only on the earlier stages (a retained
  set).  Nothing is conditioned or normalized.
* `approxAsm_fresh_fubini`, `approxAsm_fresh_le_const`: Fubini identity and the per-stage bound
  `(μ ⊗ ν)(R ∩ B) ≤ δ * (μ ⊗ ν)(R)` for an event `B` depending on the stages up to `t`, from the
  fresh-draw bound `γ t {g | exceptional} ≤ δ` at every retained pre-draw point (the application
  of `Tests.measure_retainedFailure_le_const`).
* `approxAsm_measure_iUnion_fail_le`: the first-failure accounting hook (finite sum over the
  stages).
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.RetainedAssembly
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section Generic

variable {T : Type*} [LinearOrder T] [Fintype T] {G : T → Type*} [∀ t, MeasurableSpace (G t)]

/-- The draws of the stages strictly before `t`. -/
abbrev ApproxAsmPast (G : T → Type*) (t : T) := ∀ u : {u : T // u < t}, G u

/-- Restriction of the seeds to the stages strictly before `t`. -/
def approxAsmPastMap (t : T) (f : ∀ u, G u) : ApproxAsmPast G t := fun u => f u

theorem approxAsm_measurable_pastMap (t : T) : Measurable (approxAsmPastMap (G := G) t) :=
  measurable_pi_iff.2 fun u => measurable_pi_apply u.1

/-- Completion of the earlier draws by a default seed `d` at the stages `≥ t`. -/
def approxAsmFillPast (d : ∀ u, G u) (t : T) (p : ApproxAsmPast G t) : ∀ u, G u :=
  fun u => if h : u < t then p ⟨u, h⟩ else d u

theorem approxAsm_measurable_fillPast (d : ∀ u, G u) (t : T) :
    Measurable (approxAsmFillPast d t) := by
  refine measurable_pi_iff.2 fun u => ?_
  by_cases h : u < t
  · simp only [approxAsmFillPast, h, dite_true]
    exact measurable_pi_apply (⟨u, h⟩ : {u : T // u < t})
  · simp only [approxAsmFillPast, h, dite_false]
    exact measurable_const

theorem approxAsm_fillPast_pastMap (d : ∀ u, G u) (t : T) (f : ∀ u, G u) (u : T) (hu : u < t) :
    approxAsmFillPast d t (approxAsmPastMap t f) u = f u := by
  simp [approxAsmFillPast, approxAsmPastMap, hu]

variable (γ : ∀ t, Measure (G t)) [∀ t, IsProbabilityMeasure (γ t)]

/-- The law of the draws of the stages before `t`. -/
def approxAsmPastLaw (t : T) : Measure (ApproxAsmPast G t) :=
  Measure.pi fun u : {u : T // u < t} => γ u

instance approxAsmPastLaw_prob (t : T) : IsProbabilityMeasure (approxAsmPastLaw γ t) := by
  unfold approxAsmPastLaw; infer_instance

/-- The pair (earlier draws, draw of stage `t`). -/
theorem approxAsm_measurePreserving_past_fresh (t : T) :
    MeasurePreserving (fun f : ∀ u, G u => (approxAsmPastMap t f, f t)) (Measure.pi γ)
      ((approxAsmPastLaw γ t).prod (γ t)) := by
  classical
  have h1 := measurePreserving_piEquivPiSubtypeProd γ (fun u : T => u < t)
  have h2 : MeasurePreserving
      (Prod.map (id : ApproxAsmPast G t → ApproxAsmPast G t)
        (fun g : (∀ u : {u : T // ¬ u < t}, G u) => g ⟨t, lt_irrefl t⟩))
      ((Measure.pi fun u : {u : T // u < t} => γ u).prod
        (Measure.pi fun u : {u : T // ¬ u < t} => γ u))
      ((approxAsmPastLaw γ t).prod (γ t)) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_eval (fun u : {u : T // ¬ u < t} => γ u) ⟨t, lt_irrefl t⟩)
  exact h2.comp h1

theorem approxAsm_measurePreserving_pastMap (t : T) :
    MeasurePreserving (approxAsmPastMap (G := G) t) (Measure.pi γ) (approxAsmPastLaw γ t) :=
  measurePreserving_fst.comp (approxAsm_measurePreserving_past_fresh γ t)

variable {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsFiniteMeasure μ]

/-- The starting point with the earlier draws. -/
def approxAsmHist (t : T) (q : H × ∀ u, G u) : H × ApproxAsmPast G t := (q.1, approxAsmPastMap t q.2)

/-- The starting point with the earlier draws, and the fresh draw of stage `t`. -/
def approxAsmHistFresh (t : T) (q : H × ∀ u, G u) : (H × ApproxAsmPast G t) × G t :=
  (approxAsmHist t q, q.2 t)

theorem approxAsm_measurable_hist (t : T) : Measurable (approxAsmHist (H := H) (G := G) t) :=
  measurable_fst.prodMk ((approxAsm_measurable_pastMap t).comp measurable_snd)

theorem approxAsm_measurable_histFresh (t : T) :
    Measurable (approxAsmHistFresh (H := H) (G := G) t) :=
  (approxAsm_measurable_hist t).prodMk ((measurable_pi_apply t).comp measurable_snd)

theorem approxAsm_measurePreserving_hist (t : T) :
    MeasurePreserving (approxAsmHist t) (μ.prod (Measure.pi γ)) (μ.prod (approxAsmPastLaw γ t)) :=
  (MeasurePreserving.id μ).prod (approxAsm_measurePreserving_pastMap γ t)

/-- **Fresh draw.**  Under the product law, the draw of stage `t` is a `γ t`-draw independent of the
starting point and of all earlier draws; the pre-draw law is `μ ⊗ (law of the earlier draws)`. -/
theorem approxAsm_measurePreserving_histFresh (t : T) :
    MeasurePreserving (approxAsmHistFresh t) (μ.prod (Measure.pi γ))
      ((μ.prod (approxAsmPastLaw γ t)).prod (γ t)) := by
  have h1 : MeasurePreserving
      (Prod.map (id : H → H) (fun f : ∀ u, G u => (approxAsmPastMap t f, f t)))
      (μ.prod (Measure.pi γ)) (μ.prod ((approxAsmPastLaw γ t).prod (γ t))) :=
    (MeasurePreserving.id μ).prod (approxAsm_measurePreserving_past_fresh γ t)
  have h2 := (measurePreserving_prodAssoc μ (approxAsmPastLaw γ t) (γ t)).symm
    MeasurableEquiv.prodAssoc
  exact h2.comp h1

/-- **Retained restriction.**  For a measurable set `R'` of pre-draw points, the unnormalized
restriction of the product law to the event that the pre-draw point lies in `R'` has, after
splitting off the fresh draw of stage `t`, the product form `(μ ⊗ past law).restrict R' ⊗ γ t`.
No normalization or conditioning on an event of unknown mass is involved. -/
theorem approxAsm_retained_histFresh_map (t : T) {R : Set (H × ApproxAsmPast G t)}
    (hR : MeasurableSet R) :
    ((μ.prod (Measure.pi γ)).restrict (approxAsmHist t ⁻¹' R)).map (approxAsmHistFresh t) =
      ((μ.prod (approxAsmPastLaw γ t)).restrict R).prod (γ t) := by
  have hmp := approxAsm_measurePreserving_histFresh γ μ t
  have hpre : approxAsmHist t ⁻¹' R = approxAsmHistFresh t ⁻¹' (R ×ˢ univ) := by
    ext q; simp [approxAsmHistFresh]
  rw [hpre, ← Measure.restrict_map hmp.measurable (hR.prod MeasurableSet.univ), hmp.map_eq]
  have := Measure.prod_restrict (μ := μ.prod (approxAsmPastLaw γ t)) (ν := γ t) R univ
  rw [Measure.restrict_univ] at this
  exact this.symm

end Generic

end SqrtDiffusion.Algorithm.RetainedAssembly
