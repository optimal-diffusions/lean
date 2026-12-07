import SqrtDiffusion.Algorithm.Execution.ObservedJointCount

/-! # Chronological observations of only the coarse arrays actually returned

A baseline rejection exposes one array. Later constructors expose two prefix
arrays; the remainder consists exactly of the returned auxiliary sublists.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory
variable {ι : Type*} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "O" => MomentObservation J ι
local notation "MR" => Tests.ExactMomentRun (ι := ι) J
variable (s h δ : ℝ)

def prefixJointPair (z cache : E) (r0 r1 : MR) : List O :=
  [momentObservation s 1 δ z r0,
    momentObservation s (Real.exp (3*h)) δ (Predictor.directEulerCurve s z cache (s+3*h)) r1]

def coarsePrefixJointObservations (z : E) : CoarsePrefixResult J ι → List O
  | .startRejected _ r0 => [momentObservation s 1 δ z r0]
  | .lookaheadRejected cache r0 r1 => prefixJointPair s h δ z cache r0 r1
  | .mixedRejected cache r0 r1 _ => prefixJointPair s h δ z cache r0 r1
  | .ready cache r0 r1 _ => prefixJointPair s h δ z cache r0 r1

def coarseAuxJointObservation (r : CoarseAuxRecord J ι) : O :=
  momentObservation s (Real.exp (3*h)) δ r.2.1 r.2.2.2

def coarseRoundJointObservations (r : CoarseRoundRecord J ι) : List O :=
  r.2.2.map (coarseAuxJointObservation s h δ)

def coarseJointObservations (z : E) (r : CoarsePreparedResult J ι) : List O :=
  coarsePrefixJointObservations s h δ z r.1 ++
    r.2.2.2.2.flatMap (coarseRoundJointObservations s h δ)

variable {α : Type*} [MeasurableSpace α]

omit s h δ [Fintype ι] in
theorem measurable_momentObservation {s v δ : α → ℝ} {x : α → E} {m : α → MR}
    (hs : Measurable s) (hv : Measurable v) (hd : Measurable δ) (hx : Measurable x) (hm : Measurable m) :
    Measurable (fun a => momentObservation (s a) (v a) (δ a) (x a) (m a)) :=
  hs.prodMk (hv.prodMk (hd.prodMk (hx.prodMk hm)))

theorem measurable_prefixJointPair {z cache : α → E} {r0 r1 : α → MR}
    (hz : Measurable z) (hc : Measurable cache) (h0 : Measurable r0) (h1 : Measurable r1) :
    Measurable (fun a => prefixJointPair s h δ (z a) (cache a) (r0 a) (r1 a)) := by
  have he : Measurable (fun a => Predictor.directEulerCurve s (z a) (cache a) (s+3*h)) := by
    unfold Predictor.directEulerCurve
    change Measurable (z + (fun _ : α => (Real.exp (s+3*h-s)-1 : ℝ)) • cache)
    exact hz.add ((measurable_const (a := (Real.exp (s+3*h-s)-1 : ℝ))).smul hc)
  exact measurable_finiteList_cons (measurable_momentObservation measurable_const measurable_const measurable_const hz h0)
    (measurable_finiteList_cons (measurable_momentObservation measurable_const measurable_const measurable_const he h1) measurable_const)

theorem measurable_coarsePrefixJointObservations :
    Measurable (fun q : E × CoarsePrefixResult J ι => coarsePrefixJointObservations s h δ q.1 q.2) := by
  let f : E × PrefixData J ι → List O := fun q =>
    Sum.elim (fun d => [momentObservation s 1 δ q.1 d.2])
      (Sum.elim (fun d => prefixJointPair s h δ q.1 d.1 d.2.1 d.2.2)
        (Sum.elim (fun d => prefixJointPair s h δ q.1 d.1 d.2.1 d.2.2.1)
          (fun d => prefixJointPair s h δ q.1 d.1 d.2.1 d.2.2.1))) q.2
  have hf : Measurable f := by
    apply measurable_prod_sum_cases f
    · exact measurable_finiteList_cons
        (measurable_momentObservation measurable_const measurable_const measurable_const measurable_fst measurable_snd.snd)
        measurable_const
    · apply measurable_prod_sum_cases
      · exact measurable_prefixJointPair s h δ measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd
      · apply measurable_prod_sum_cases
        · exact measurable_prefixJointPair s h δ measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
        · exact measurable_prefixJointPair s h δ measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
  convert hf.comp (measurable_fst.prodMk ((prefixDataMeasurableEquiv J).measurable.comp measurable_snd)) using 1
  funext q
  rcases q with ⟨z,r⟩
  cases r <;> rfl

omit [Fintype ι] in
theorem measurable_coarseAuxJointObservation : Measurable (coarseAuxJointObservation (ι := ι) (J := J) s h δ) := by
  unfold coarseAuxJointObservation
  exact measurable_momentObservation measurable_const measurable_const measurable_const measurable_snd.fst measurable_snd.snd.snd

omit [Fintype ι] in
theorem measurable_coarseRoundJointObservations : Measurable (coarseRoundJointObservations (ι := ι) (J := J) s h δ) := by
  unfold coarseRoundJointObservations
  exact (measurable_finiteList_map _ (measurable_coarseAuxJointObservation s h δ)).comp measurable_snd.snd

theorem measurable_coarseJointObservations :
    Measurable (fun q : E × CoarsePreparedResult J ι => coarseJointObservations s h δ q.1 q.2) := by
  have hp : Measurable (fun q : E × CoarsePreparedResult J ι => coarsePrefixJointObservations s h δ q.1 q.2.1) :=
    (measurable_coarsePrefixJointObservations (ι := ι) (J := J) s h δ).comp
    (measurable_fst.prodMk measurable_snd.fst)
  have hr : Measurable (fun rs : List (CoarseRoundRecord J ι) => rs.flatMap (coarseRoundJointObservations s h δ)) := by
    simpa only [Function.comp_def, List.flatMap_def] using measurable_finiteList_flatten.comp
      (measurable_finiteList_map _ (measurable_coarseRoundJointObservations s h δ))
  exact measurable_finiteList_append hp (hr.comp measurable_snd.snd.snd.snd.snd)

/-- Skipped arrays never appear, independently of any probabilistic interpretation. -/
theorem coarsePrefixJointObservations_length (z : E) (r : CoarsePrefixResult J ι) :
    (coarsePrefixJointObservations s h δ z r).length = if r.startPassed then 2 else 1 := by
  cases r <;> rfl

end SqrtDiffusion.Algorithm.Execution
