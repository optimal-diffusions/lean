import SqrtDiffusion.Algorithm.NovemberFORSSourceAttempt
import Mathlib.Algebra.BigOperators.Fin

/-! The paid implementation draws Fin n factors, while the i.i.d. Poisson
analysis uses an infinite factor tape. Cropping is measure preserving and,
on every execution (not just almost surely), leaves the guarded decision
unchanged. The finite and infinite accepted measures are therefore equal. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

abbrev FiniteCountSeed (A : Type*) (n : ℕ) := ℕ × ((Fin n → A) × ℝ)
def finiteCountLaw (μ : Measure A) (n : ℕ) : Measure (FiniteCountSeed A n) :=
  (poissonMeasure 2).prod ((Measure.pi fun _ : Fin n => μ).prod uniformCoin)

instance (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (finiteCountLaw μ n) := by unfold finiteCountLaw; infer_instance

def cropMarks (n : ℕ) (t : ℕ → A) (i : Fin n) : A := t i
def cropCount (n : ℕ) : CountSeed A → FiniteCountSeed A n :=
  Prod.map id (Prod.map (cropMarks n) id)

theorem cropMarks_preserving (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (cropMarks n)
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.pi fun _ : Fin n => μ) := by
  let I := Finset.range n
  let e : I ≃ Fin n := ⟨fun i => ⟨i.1, Finset.mem_range.mp i.2⟩,
    fun i => ⟨i.1,Finset.mem_range.mpr i.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hr : MeasurePreserving I.restrict (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.pi fun _ : I => μ) :=
    ⟨Finset.measurable_restrict I,Measure.infinitePi_map_restrict (fun _ : ℕ => μ)⟩
  have he := measurePreserving_arrowCongr' (fun _ : I => μ) (fun _ : Fin n => μ) e
    (MeasurableEquiv.refl A) (fun _ => MeasurePreserving.id μ)
  exact he.comp hr

theorem cropCount_preserving (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (cropCount n) (countSeedLaw μ) (finiteCountLaw μ n) :=
  (MeasurePreserving.id _).prod ((cropMarks_preserving μ n).prod (MeasurePreserving.id _))

def finiteMarkProduct {n : ℕ} (w : E → A → ℝ) (x : E) (j : ℕ) (t : Fin n → A) : ℝ :=
  ∏ i : Fin n, if i.val < j then w x (t i) else 1

omit [MeasurableSpace E] [MeasurableSpace A] in
theorem finiteMarkProduct_list {n : ℕ} (w : E → A → ℝ) (x : E) (j : ℕ) (t : Fin n → A) :
    finiteMarkProduct w x j t = ((List.ofFn (fun i => w x (t i))).take j).prod := by
  rw [List.prod_take_ofFn,Finset.prod_filter]; rfl

omit [MeasurableSpace E] [MeasurableSpace A] in
theorem finiteMarkProduct_crop {j n : ℕ} (hj : j ≤ n) (w : E → A → ℝ)
    (x : E) (t : ℕ → A) :
    finiteMarkProduct w x j (cropMarks n t) = markProduct w x j t := by
  rw [finiteMarkProduct_list]
  have hL : (List.ofFn (fun i : Fin n => w x (cropMarks n t i))).take j =
      List.ofFn (fun i : Fin j => w x (t i)) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hj]
    · intro i h₁ h₂; simp [cropMarks]
  rw [hL,List.prod_ofFn,Fin.prod_univ_eq_prod_range (fun i => w x (t i)) j]
  unfold markProduct
  rw [←Finset.prod_attach (Finset.range j),Finset.attach_eq_univ]

def finiteCutAccept (w : E → A → ℝ) (n : ℕ) (p : E × FiniteCountSeed A n) : Bool :=
  if p.2.1 ≤ n then (if p.2.2.2 ≤ finiteMarkProduct w p.1 p.2.1 p.2.2.1 then true else false) else false

omit [MeasurableSpace E] [MeasurableSpace A] in
theorem finiteCutAccept_crop (w : E → A → ℝ) (n : ℕ) (s : E × CountSeed A) :
    finiteCutAccept w n (s.1,cropCount n s.2) = cutAccept w n s := by
  rcases s with ⟨x,j,t,c⟩
  by_cases h : j ≤ n <;> simp [finiteCutAccept,cropCount,cutAccept,guardedAccept,h,
    finiteMarkProduct_crop]

theorem measurable_finiteCutAccept (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (n : ℕ) :
    Measurable (finiteCutAccept w n) := by
  let J := fun s : E × FiniteCountSeed A n => s.2.1
  have hJ : Measurable J := measurable_fst.comp measurable_snd
  have hp : Measurable (fun s : E × FiniteCountSeed A n =>
      finiteMarkProduct w s.1 s.2.1 s.2.2.1) := by
    apply Finset.measurable_prod
    intro i _
    apply Measurable.ite (measurableSet_lt measurable_const hJ)
    · exact hw.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    · exact measurable_const
  unfold finiteCutAccept
  apply Measurable.ite (measurableSet_le hJ measurable_const) _ measurable_const
  exact Measurable.ite (measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd)) hp)
    measurable_const measurable_const

/-- Includes the candidate coordinate and is compatible with changing its input
source (e.g. a standard Gaussian by the translated proposal readout). -/
theorem attemptCrop_preserving {F : Type*} [MeasurableSpace F] {p : Measure F} [SFinite p]
    {q : Measure E} {candidate : F → E} (hc : MeasurePreserving candidate p q)
    (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (Prod.map candidate (cropCount n)) (p.prod (countSeedLaw μ))
      (q.prod (finiteCountLaw μ n)) := hc.prod (cropCount_preserving μ n)

/-- The accepted measure of the *finite* tape gate equals the source-relative
single accepted measure on the infinite tape. -/
theorem actual_finite_cut_eq (q : Measure E) [SFinite q] (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (n : ℕ) :
    singleAccepted (q.prod (finiteCountLaw μ n)) (finiteCutAccept w n) Prod.fst =
      singleAccepted (q.prod (countSeedLaw μ)) (cutAccept w n) Prod.fst := by
  let f := Prod.map (id : E → E) (cropCount (A:=A) n)
  have hf : MeasurePreserving f (q.prod (countSeedLaw μ)) (q.prod (finiteCountLaw μ n)) :=
    attemptCrop_preserving (MeasurePreserving.id q) μ n
  have hpre : f ⁻¹' acceptanceEvent (finiteCutAccept w n) = acceptanceEvent (cutAccept w n) := by
    ext s
    exact congrArg (· = true) (finiteCutAccept_crop w n s) |>.to_iff
  rw [singleAccepted,singleAccepted,←hf.map_eq,
    Measure.restrict_map hf.measurable (measurableSet_acceptanceEvent _ (measurable_finiteCutAccept w hw n)),
    hpre,Measure.map_map measurable_fst hf.measurable]
  rfl

end SqrtDiffusion.Simulation.CCDR
