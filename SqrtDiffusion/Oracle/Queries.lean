import SqrtDiffusion.Oracle.NormalizedField
import Mathlib.Probability.Independence.Basic

/-!
# Actual randomized posterior mean estimates

The fine branch uses one score evaluation; the coarse branch uses its stored
anchor to construct the second query. The transcript records both normalized
and physical coordinates. Fresh Gaussian draws here are at a fixed nominal
point; conditional freshness in an adaptive history is a separate obligation.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Oracle
noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def queryScale (a : ℝ) : ℝ := Real.sqrt (1 + a)

lemma queryScale_pos {a : ℝ} (ha : 0 < a) : 0 < queryScale a :=
  Real.sqrt_pos.2 (by linarith)

lemma queryScale_sq {a : ℝ} (ha : 0 < a) : queryScale a ^ 2 = 1 + a :=
  Real.sq_sqrt (by linarith)

def anchorQuery (a : ℝ) (x g0 : E) : E :=
  (queryScale a)⁻¹ • (x + Real.sqrt a • g0)

def anchorEstimate (field : ℝ → E → E) (u a : ℝ) (x g0 : E) : E :=
  queryScale a • field (u - Real.log (queryScale a)) (anchorQuery a x g0)

/-- This query uses an already stored anchor. -/
def estimateQuery (a : ℝ) (x anchor g1 : E) : E :=
  (queryScale a)⁻¹ • (x + a • anchor + Real.sqrt a • g1)

def coarseEstimate (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) : E :=
  (queryScale a)⁻¹ • field (u + Real.log (queryScale a))
    (estimateQuery a x (anchorEstimate field u a x g0) g1)

lemma anchor_noiseVariance (u : ℝ) {a : ℝ} (ha : 0 < a) :
    noiseVariance (u - Real.log (queryScale a)) = noiseVariance u * (1 + a) := by
  unfold noiseVariance
  rw [show -2 * (u - Real.log (queryScale a)) =
    -2 * u + 2 * Real.log (queryScale a) by ring,
    Real.exp_add, show Real.exp (2 * Real.log (queryScale a)) = queryScale a ^ 2 from by
      simpa using (Real.exp_nat_mul (Real.log (queryScale a)) 2).trans
        (by rw [Real.exp_log (queryScale_pos ha)]), queryScale_sq ha]

lemma estimate_noiseVariance (u : ℝ) {a : ℝ} (ha : 0 < a) :
    noiseVariance (u + Real.log (queryScale a)) = noiseVariance u / (1 + a) := by
  unfold noiseVariance
  rw [show -2 * (u + Real.log (queryScale a)) =
    -2 * u - 2 * Real.log (queryScale a) by ring,
    Real.exp_sub, show Real.exp (2 * Real.log (queryScale a)) = queryScale a ^ 2 from by
      simpa using (Real.exp_nat_mul (Real.log (queryScale a)) 2).trans
        (by rw [Real.exp_log (queryScale_pos ha)]), queryScale_sq ha]

/-- A normalized query and the physical score evaluation it requests. -/
structure ScoreEvaluation where
  time : ℝ
  point : E

def ScoreEvaluation.variance (q : ScoreEvaluation (ι := ι)) : ℝ := noiseVariance q.time

def ScoreEvaluation.physicalPoint (q : ScoreEvaluation (ι := ι)) : E :=
  noiseScale q.time • q.point

def ScoreEvaluation.evaluate (q : ScoreEvaluation (ι := ι)) (score : ℝ → E → E) : E :=
  q.point + noiseScale q.time • score q.variance q.physicalPoint

omit [Fintype ι] in
lemma ScoreEvaluation.evaluate_eq (q : ScoreEvaluation (ι := ι)) (score : ℝ → E → E) :
    q.evaluate score = normalizedField score q.time q.point := rfl

inductive EstimateBranch
  | fine
  | coarse
  deriving DecidableEq

structure EstimateRun where
  value : E
  evaluations : List (ScoreEvaluation (ι := ι))

/-- The trace is assembled in the same order as the two actual field calls. -/
def runEstimate (branch : EstimateBranch) (field : ℝ → E → E)
    (u a : ℝ) (x g0 g1 : E) : EstimateRun (ι := ι) :=
  let q0 : ScoreEvaluation (ι := ι) := ⟨u - Real.log (queryScale a), anchorQuery a x g0⟩
  let anchor := queryScale a • field q0.time q0.point
  match branch with
  | .fine => ⟨anchor, [q0]⟩
  | .coarse =>
    let q1 : ScoreEvaluation (ι := ι) :=
      ⟨u + Real.log (queryScale a), estimateQuery a x anchor g1⟩
    ⟨(queryScale a)⁻¹ • field q1.time q1.point, [q0, q1]⟩

omit [Fintype ι] in
lemma runEstimate_fine_value (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    (runEstimate .fine field u a x g0 g1).value = anchorEstimate field u a x g0 := rfl

omit [Fintype ι] in
lemma runEstimate_coarse_value (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    (runEstimate .coarse field u a x g0 g1).value = coarseEstimate field u a x g0 g1 := rfl

omit [Fintype ι] in
lemma runEstimate_fine_count (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    (runEstimate .fine field u a x g0 g1).evaluations.length = 1 := rfl

omit [Fintype ι] in
lemma runEstimate_coarse_count (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    (runEstimate .coarse field u a x g0 g1).evaluations.length = 2 := rfl

omit [Fintype ι] in
/-- One physical score evaluation computes the fine branch. -/
lemma runEstimate_fine_score (score : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    (runEstimate .fine (normalizedField score) u a x g0 g1).value =
      queryScale a • (ScoreEvaluation.mk (u - Real.log (queryScale a))
        (anchorQuery a x g0)).evaluate score := rfl

omit [Fintype ι] in
/-- The coarse query is computed from the stored result of the anchor call. -/
lemma runEstimate_coarse_score (score : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    (runEstimate .coarse (normalizedField score) u a x g0 g1).value =
      let q0 : ScoreEvaluation (ι := ι) := ⟨u - Real.log (queryScale a), anchorQuery a x g0⟩
      let anchor := queryScale a • q0.evaluate score
      let q1 : ScoreEvaluation (ι := ι) :=
        ⟨u + Real.log (queryScale a), estimateQuery a x anchor g1⟩
      (queryScale a)⁻¹ • q1.evaluate score := rfl

/-- A stored estimate may be rescaled without appending score evaluations. -/
def rescaleCache (s u : ℝ) (stored : EstimateRun (ι := ι)) : EstimateRun (ι := ι) :=
  ⟨Real.exp (u - s) • stored.value, stored.evaluations⟩

omit [Fintype ι] in
lemma rescaleCache_value (s u : ℝ) (stored : EstimateRun (ι := ι)) :
    (rescaleCache s u stored).value = Real.exp (u - s) • stored.value := rfl

omit [Fintype ι] in
lemma rescaleCache_evaluations (s u : ℝ) (stored : EstimateRun (ι := ι)) :
    (rescaleCache s u stored).evaluations = stored.evaluations := rfl

omit [Fintype ι] in
lemma rescaleCache_self (s : ℝ) (stored : EstimateRun (ι := ι)) :
    rescaleCache s s stored = stored := by cases stored; simp [rescaleCache]

/-- Joint nominal parameters and fresh draws, for the measurable map statements. -/
abbrev NominalDraw (ι : Type*) [Fintype ι] :=
  (ℝ × ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

lemma measurable_anchorEstimate {field : ℝ → E → E}
    (hfield : Measurable (Function.uncurry field)) :
    Measurable (fun p : NominalDraw ι => anchorEstimate field p.1.1 p.1.2 p.2.1 p.2.2.1) := by
  have hp : Measurable (fun p : NominalDraw ι =>
      (p.1.1 - Real.log (queryScale p.1.2), anchorQuery p.1.2 p.2.1 p.2.2.1)) := by
    unfold anchorQuery queryScale
    fun_prop
  have hf := hfield.comp hp
  have hb : Measurable (fun p : NominalDraw ι => queryScale p.1.2) := by
    unfold queryScale
    fun_prop
  exact hb.smul hf

lemma measurable_coarseEstimate {field : ℝ → E → E}
    (hfield : Measurable (Function.uncurry field)) :
    Measurable (fun p : NominalDraw ι =>
      coarseEstimate field p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have ha := measurable_anchorEstimate hfield
  have hp : Measurable (fun p : NominalDraw ι =>
      (p.1.1 + Real.log (queryScale p.1.2),
        estimateQuery p.1.2 p.2.1 (anchorEstimate field p.1.1 p.1.2 p.2.1 p.2.2.1) p.2.2.2)) := by
    unfold estimateQuery queryScale
    fun_prop
  have hf := hfield.comp hp
  have hb : Measurable (fun p : NominalDraw ι => (queryScale p.1.2)⁻¹) := by
    unfold queryScale
    fun_prop
  exact hb.smul hf

lemma measurable_runEstimate_value (branch : EstimateBranch) {field : ℝ → E → E}
    (hfield : Measurable (Function.uncurry field)) :
    Measurable (fun p : NominalDraw ι =>
      (runEstimate branch field p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2).value) := by
  cases branch
  · exact measurable_anchorEstimate hfield
  · exact measurable_coarseEstimate hfield

/-- Two genuinely independent standard Gaussian draws for a fixed nominal point. -/
def freshGaussianLaw : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)

lemma freshGaussianLaw_fst : (freshGaussianLaw (ι := ι)).map Prod.fst = stdGaussian E := by
  simp [freshGaussianLaw, Measure.map_fst_prod]

lemma freshGaussianLaw_snd : (freshGaussianLaw (ι := ι)).map Prod.snd = stdGaussian E := by
  simp [freshGaussianLaw, Measure.map_snd_prod]

lemma freshGaussianLaw_independent :
    IndepFun (Prod.fst : E × E → E) Prod.snd (freshGaussianLaw (ι := ι)) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

lemma measurable_fixed_runEstimate_value (branch : EstimateBranch) {field : ℝ → E → E}
    (hfield : Measurable (Function.uncurry field)) (u a : ℝ) (x : E) :
    Measurable (fun g : E × E => (runEstimate branch field u a x g.1 g.2).value) :=
  (measurable_runEstimate_value branch hfield).comp
    (show Measurable (fun g : E × E => ((u, a), (x, g.1, g.2))) from by fun_prop)

end
end SqrtDiffusion.Oracle
