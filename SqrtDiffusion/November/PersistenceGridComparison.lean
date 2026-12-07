import SqrtDiffusion.November.PersistenceInnovationHistory
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Physical endpoint at time t as a function of the accumulated clock noise. -/
def persistenceDecode (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η : ℝ) (hH : 0≤H)
    (z : E) (t : ℝ) (noise : E) :=
  let v := (1-η)*t
  (exp (η*t))⁻¹ • (startFlow π₀ hD hm s H hH z v+
    guideClock η t • (exp v • posteriorMean π₀ s z)+noise)

def persistenceGridFeedback (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R : ℝ) (hH : 0≤H)
    (z : E) (t : ℕ → ℝ) (j : ℕ) (w : WindowHistory E j) :=
  let x := persistenceDecode π₀ hD hm s H η hH z (t j) (windowHistoryNoise (guideClock η ∘ t) j w)
  persistenceCellShift η (t j) (t (j+1)-t j) (persistenceClipField π₀ hD hm s H η R hH z (t j) x)

theorem measurable_persistenceGridFeedback (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R : ℝ) (hH : 0≤H)
    (z : E) (t : ℕ → ℝ) (j : ℕ) :
    Measurable (persistenceGridFeedback π₀ hD hm s H η R hH z t j) := by
  have m := measurable_windowHistoryNoise (ι:=ι) (guideClock η ∘ t) j
  have md : Measurable (persistenceDecode π₀ hD hm s H η hH z (t j)) := by unfold persistenceDecode;fun_prop
  have mx := md.comp m
  have mm := (measurable_posteriorMean π₀).comp ((measurable_const (a:=s+t j)).prodMk mx)
  change Measurable (fun w => _ • windowClip R ((1+η) • posteriorMean π₀ (s+t j)
    (persistenceDecode π₀ hD hm s H η hH z (t j) (windowHistoryNoise (guideClock η ∘ t) j w))-_))
  exact ((measurable_windowClip R).comp ((mm.const_smul (1+η)).sub (measurable_const (a:=persistenceForce π₀ hD hm s H η hH z (t j))))).const_smul (exp (η*t j)*(t (j+1)-t j)/sqrt (guideClock η (t j+(t (j+1)-t j))-guideClock η (t j)))

def persistenceGridEndpoint (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R : ℝ) (hH : 0≤H)
    (z : E) (t : ℕ → ℝ) (n : ℕ) : Measure E :=
  (windowHistoryShifted (persistenceGridFeedback π₀ hD hm s H η R hH z t) n).map
    (persistenceDecode π₀ hD hm s H η hH z (t n) ∘ windowHistoryNoise (guideClock η ∘ t) n)

/-- True predictable clipped correction, evaluated on its own perturbed
history. The comparator has the exact continuous guide endpoint for every
mesh, with no net, covariance or score premises. -/
theorem persistenceGrid_bounded_loss (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R : ℝ) (hH : 0≤H)
    (z : E) (t : ℕ → ℝ) (zero : t 0=0) (inc : Monotone t) (n : ℕ) (he : 0<η) (hR : 0≤R)
    {p : ℝ} (hp : 0≤p) (budget : (1+2*p)*(t n*R^2/(2*η))≤1)
    (φ : E → ℝ≥0∞) (mφ : Measurable φ) (hφ : ∀ x,φ x≤1) :
    (∫⁻ x,φ x ∂persistenceGridEndpoint π₀ hD hm s H η R hH z t n) ≤
      windowExp 1*(∫⁻ x,φ x ∂regularStartAffineEndpoint π₀ hD hm s H hH η (t n) z)+windowExp (-p) := by
  let v := persistenceGridFeedback π₀ hD hm s H η R hH z t
  let a := guideClock η ∘ t
  let F := persistenceDecode π₀ hD hm s H η hH z (t n)
  have mf : Measurable F := by dsimp only [F];unfold persistenceDecode;fun_prop
  have mv := measurable_persistenceGridFeedback π₀ hD hm s H η R hH z t
  let cost := fun j => (t (j+1)-t j)*R^2/(2*η)
  have normb (j : ℕ) (x : WindowHistory E j) : ‖v j x‖^2≤cost j := by
    apply persistenceCellShift_energy he (sub_nonneg.mpr (inc (Nat.le_succ _)))
    exact (windowClip_norm hR _).trans_le (min_le_left _ _)
  have sum : (∑ j∈Finset.range n,cost j)=t n*R^2/(2*η) := by
    clear budget mf F
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [Finset.sum_range_succ,ih];dsimp [cost];ring
  have : IsProbabilityMeasure (windowHistoryShifted v n) := windowHistoryShifted_prob _ mv _
  have hist := windowHistory_bound v mv cost normb n
  rw [sum] at hist
  let noise := windowHistoryNoise (ι:=ι) a n
  have mn := measurable_windowHistoryNoise (ι:=ι) a n
  have bd := window_innovation_loss _ _ hist hp budget (φ ∘ F ∘ noise)
    ((mφ.comp mf).comp mn) (fun w => hφ _)
  have vn := windowHistoryNoise_law (ι:=ι) a (by simp [a,zero,guideClock]) ((guideClock_mono he.le).comp inc) n
  have law := congrArg (fun μ : Measure E => μ.map F) vn
  rw [Measure.map_map mf mn,Measure.map_map mf (by fun_prop)] at law
  have ca : a n=exp (η*t n)^2-1 := by simp [a,guideClock,two_mul,exp_add,pow_two]
  have ref : (windowHistoryReference ι n).map (F ∘ noise) = regularStartAffineEndpoint π₀ hD hm s H hH η (t n) z := by
    convert law using 1
    simp [regularStartAffineEndpoint,Function.comp_def,F,persistenceDecode,←ca,a]
  rw [persistenceGridEndpoint,←ref,lintegral_map mφ (mf.comp mn),lintegral_map mφ (mf.comp mn)]
  exact bd

end SqrtDiffusion.November
