import SqrtDiffusion.Predictor.NovemberCausalExactFlow
import SqrtDiffusion.Predictor.NovemberCausalHorizonTiming
import SqrtDiffusion.Predictor.NovemberCausalPrefixGate

/-! The data for the full-horizon square mesh in the revised November draft.
The build pairs literal paid times with the oracle-free nominal marginal. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {X : Type*} {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def fullHorizonData (s h η c : ℝ) {m J r : ℕ}
    (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : X → E) (learned : ℝ → E → E) : FixedPredictorData X E r :=
  ⟨squareMesh h m J r hm hr, s, c*η*h, z, cache, learned⟩

/-- Number of paid interior nodes, with chronological tape coordinate j
corresponding to physical node j+1, not to the cache or the output. -/
def fullHorizonPaidCount (m J : ℕ) : ℕ := (J+1)*m-1

omit [Fintype ι] in
theorem fullHorizon_paid_time_mem {s h η c : ℝ} (hh : 0 < h)
    {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : X → E) (learned : ℝ → E → E)
    (i : Fin (fullHorizonPaidCount m J)) :
    (fullHorizonData (J := J) s h η c hm hr z cache learned).level i.val ∈ Icc s (s+h) := by
  have hstep := elapsedTime_lt_succ hh hm J
  have hmono := (strictMono_nat_of_lt_succ hstep).monotone
  have htop : i.val+1 ≤ (J+1)*m := by have hi := i.isLt; unfold fullHorizonPaidCount at hi; omega
  change s ≤ s + elapsedTime h m J (i.val+1) ∧ s + elapsedTime h m J (i.val+1) ≤ s+h
  have hzero := hmono (Nat.zero_le (i.val+1))
  rw [elapsedTime_zero] at hzero
  have hu := hmono htop
  rw [elapsedTime_terminal h J hm] at hu
  exact ⟨by linarith, by linarith⟩

omit [Fintype ι] in
theorem fullHorizon_paid_queried_time_le {s h η c : ℝ} (hh : 0 < h)
    (hη : 0 ≤ η) (hc : 0 ≤ c) {m J r : ℕ} (hm : 0 < m) (hJ : 0 < J)
    (hr : 2*r^2 ≤ m) (hmargin : c*η*(m : ℝ) ≤ 1)
    (z cache : X → E) (learned : ℝ → E → E)
    (i : Fin (fullHorizonPaidCount m J)) :
    (fullHorizonData (J := J) s h η c hm hr z cache learned).queriedLevel i.val ≤ s+h := by
  have hi : i.val+1 < (J+1)*m := by
    have h := i.isLt
    unfold fullHorizonPaidCount at h
    omega
  exact fullHorizon_query_le_step_end hh hη hm hJ hc hmargin hi s

variable [MeasurableSpace X]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Exact nominal point and law as consumed by the full-horizon tape
argument. This is the actual noiseless flow with input equal to the block
start, even when the recorded base state includes a randomized cache. -/
theorem fullHorizon_nominal_references {s h η c D : ℝ} (hh : 0 < h)
    (hD : 0 ≤ D) (hmoment : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : X → E) (learned : ℝ → E → E)
    (μ : Measure X) (hz : Measurable z) (hstart : μ.map z ≤ Channel.outputLaw prior s) :
    let d := fullHorizonData (J := J) s h η c hm hr z cache learned
    ∀ i : Fin (fullHorizonPaidCount m J),
      ∃ t : Icc s (s+h), (t : ℝ) = d.level i.val ∧
        Measurable (fun x => exactFlow prior hD hmoment (le_add_of_nonneg_right hh.le) (z x) t) ∧
        μ.map (fun x => exactFlow prior hD hmoment (le_add_of_nonneg_right hh.le) (z x) t)
          ≤ Channel.outputLaw prior (d.level i.val) := by
  intro d i
  let t : Icc s (s+h) := ⟨d.level i.val, fullHorizon_paid_time_mem hh hm hr z cache learned i⟩
  let hsb : s ≤ s+h := le_add_of_nonneg_right hh.le
  refine ⟨t,rfl,(measurable_exactFlow_eval prior hD hmoment hsb t).comp hz,?_⟩
  exact exactFlow_reference_law_le prior hD hmoment hsb μ z hz hstart t

end SqrtDiffusion.Predictor.NovemberCausal
