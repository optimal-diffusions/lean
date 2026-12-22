import SqrtDiffusion.CurrentUpper.GoodPrefixKernel
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.CompMap

/-! A single measurable state retains the initial state and every actual
recorded decision/endpoint. Reading the first n records is measurable and
does not expose the private corrector randomness. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

abbrev RetainedHistory (X U : Type*) := X × (X × (ℕ × (ℕ → U×X)))

def retainedInitial (h : RetainedHistory X U) : X:=h.1
def retainedCurrent (h : RetainedHistory X U) : X:=h.2.1
def retainedLength (h : RetainedHistory X U) : ℕ:=h.2.2.1
def retainedRecords (h : RetainedHistory X U) : ℕ → U×X:=h.2.2.2

theorem measurable_retainedInitial : Measurable (retainedInitial (X:=X) (U:=U)):=measurable_fst
theorem measurable_retainedCurrent : Measurable (retainedCurrent (X:=X) (U:=U)):=measurable_snd.fst
theorem measurable_retainedLength : Measurable (retainedLength (X:=X) (U:=U)):=measurable_snd.snd.fst
theorem measurable_retainedRecords : Measurable (retainedRecords (X:=X) (U:=U)):=measurable_snd.snd.snd

def retainedStart (pad : U×X) (x : X) : RetainedHistory X U:=(x,x,0,fun _ => pad)

theorem measurable_retainedStart (pad : U×X) : Measurable (retainedStart pad):=
  measurable_id.prodMk (measurable_id.prodMk (measurable_const.prodMk measurable_const))

def retainedPush (v : (RetainedHistory X U × U) × X) : RetainedHistory X U:=
  (v.1.1.1,v.2,retainedLength v.1.1+1,
    Function.update (retainedRecords v.1.1) (retainedLength v.1.1) (v.1.2,v.2))

theorem measurable_retainedPush : Measurable (retainedPush (X:=X) (U:=U)):=by
  classical
  have hm : Measurable (fun v : (RetainedHistory X U × U) × X =>
      Function.update (retainedRecords v.1.1) (retainedLength v.1.1) (v.1.2,v.2)):=by
    apply Measurable.of_eval
    intro j
    have hindex : Measurable (fun v : (RetainedHistory X U × U) × X => retainedLength v.1.1):=
      measurable_retainedLength.comp measurable_fst.fst
    have hset : MeasurableSet {v : (RetainedHistory X U × U) × X | j=retainedLength v.1.1}:=
      measurableSet_eq_fun measurable_const hindex
    have hval : Measurable (fun v : (RetainedHistory X U × U) × X => (v.1.2,v.2)):=
      measurable_fst.snd.prodMk measurable_snd
    have hold : Measurable (fun v : (RetainedHistory X U × U) × X => retainedRecords v.1.1 j):=
      (measurable_pi_apply j).comp (measurable_retainedRecords.comp measurable_fst.fst)
    simpa only [Function.update_apply] using hval.ite hset hold
  exact measurable_fst.fst.fst.prodMk (measurable_snd.prodMk
    (((measurable_retainedLength.comp measurable_fst.fst).add measurable_const).prodMk hm))

def retainedFiniteProjection (n : ℕ) (h : RetainedHistory X U) : X × (Fin n → U×X):=
  (retainedInitial h,fun i => retainedRecords h i.val)

theorem measurable_retainedFiniteProjection (n : ℕ) :
    Measurable (retainedFiniteProjection (X:=X) (U:=U) n):=
  measurable_retainedInitial.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply i.val).comp measurable_retainedRecords)

/-- A chosen part of each decision can be reported after removing unused
candidate arrays, while retaining the same endpoint. -/
def retainedReportedProjection {V : Type*} (report : U → V) (n : ℕ) (h : RetainedHistory X U) :
    X × (Fin n → V×X):=(retainedInitial h,fun i => (report (retainedRecords h i.val).1,(retainedRecords h i.val).2))

theorem measurable_retainedReportedProjection {V : Type*} [MeasurableSpace V]
    (report : U → V) (hm : Measurable report) (n : ℕ) :
    Measurable (retainedReportedProjection (X:=X) report n):=by
  apply measurable_retainedInitial.prodMk
  apply Measurable.of_eval
  intro i
  have hp : Measurable (fun h : RetainedHistory X U => retainedRecords h i.val):=
    (measurable_pi_apply i.val).comp measurable_retainedRecords
  exact (hm.comp hp.fst).prodMk hp.snd

def retainedDecision (D : Kernel X U) : Kernel (RetainedHistory X U) U:=
  D.comap retainedCurrent measurable_retainedCurrent

def retainedCompletion (K : Kernel (X×U) X) : Kernel (RetainedHistory X U × U) (RetainedHistory X U):=
  ((Kernel.id : Kernel (RetainedHistory X U × U) (RetainedHistory X U × U)) ×ₖ
    K.comap (fun v => (retainedCurrent v.1,v.2))
      ((measurable_retainedCurrent.comp measurable_fst).prodMk measurable_snd)).map retainedPush

instance (D : Kernel X U) [IsMarkovKernel D] : IsMarkovKernel (retainedDecision D):=by
  unfold retainedDecision
  infer_instance
instance (K : Kernel (X×U) X) [IsMarkovKernel K] : IsMarkovKernel (retainedCompletion K):=
  Kernel.IsMarkovKernel.map _ measurable_retainedPush

omit [MeasurableSpace X] [MeasurableSpace U] in
@[simp] theorem retainedPush_current (v : (RetainedHistory X U × U) × X) :
    retainedCurrent (retainedPush v)=v.2:=rfl
omit [MeasurableSpace X] [MeasurableSpace U] in
@[simp] theorem retainedPush_initial (v : (RetainedHistory X U × U) × X) :
    retainedInitial (retainedPush v)=retainedInitial v.1.1:=rfl
omit [MeasurableSpace X] [MeasurableSpace U] in
@[simp] theorem retainedPush_length (v : (RetainedHistory X U × U) × X) :
    retainedLength (retainedPush v)=retainedLength v.1.1+1:=rfl
omit [MeasurableSpace X] [MeasurableSpace U] in
@[simp] theorem retainedPush_last (v : (RetainedHistory X U × U) × X) :
    retainedRecords (retainedPush v) (retainedLength v.1.1)=(v.1.2,v.2):=by
  simp only [retainedRecords,retainedPush,retainedLength,Function.update_self]

theorem retainedCompletion_current (K : Kernel (X×U) X) [IsMarkovKernel K] :
    (retainedCompletion K).map retainedCurrent=
      K.comap (fun v => (retainedCurrent v.1,v.2))
        ((measurable_retainedCurrent.comp measurable_fst).prodMk measurable_snd) := by
  unfold retainedCompletion
  rw [←Kernel.map_comp_right _ measurable_retainedPush measurable_retainedCurrent]
  have he : retainedCurrent (X:=X) (U:=U) ∘ retainedPush=Prod.snd:=rfl
  rw [he,←Kernel.snd_eq]
  exact Kernel.snd_prod _ _

end SqrtDiffusion.CurrentUpper
