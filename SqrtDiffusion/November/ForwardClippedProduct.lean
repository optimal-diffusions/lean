import SqrtDiffusion.November.OccupationWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace SqrtDiffusion.November

def occupationSpeed (f : ℝ → ℝ) (rate q t : ℝ) : ℝ :=
  if rate*(∫ u in 0..t, f u) < 2*q then exp (rate*(∫ u in 0..t, f u))*(rate*f t) else 0

theorem occupationSpeed_data (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (rate q : ℝ) (hr : 0 ≤ rate) :
    (∀ t, HasDerivWithinAt (occupationWeight f rate q) (occupationSpeed f rate q t) (Ici t) t) ∧
    (∀ a b, IntervalIntegrable (occupationSpeed f rate q) volume a b) := by
  let A := fun v : ℝ ↦ rate*(∫ u in 0..v, f u)
  have da v : HasDerivAt A (rate*f v) v :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul rate
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun t ↦ (da t).continuousAt
  have mono : Monotone A := monotone_of_deriv_nonneg (fun t ↦ (da t).differentiableAt)
    (fun t ↦ (da t).deriv ▸ mul_nonneg hr (hp t))
  constructor
  · intro t
    by_cases h : A t < 2*q
    · have eq : occupationWeight f rate q =ᶠ[𝓝 t] fun u ↦ exp (A u) :=
        (ca.continuousAt.eventually_lt continuousAt_const h).mono fun u hu ↦ by
          change exp (min (A u) _) = _; rw [min_eq_left hu.le]
      change HasDerivWithinAt _ (if A t < 2*q then _ else _) _ _
      simp only [h,ite_true]
      exact (eq.hasDerivAt_iff.mpr (da t).exp).hasDerivWithinAt
    · have eq : Set.EqOn (occupationWeight f rate q) (fun _ ↦ exp (2*q)) (Ici t) := by
        intro u hu
        change exp (min (A u) _) = _
        rw [min_eq_right ((le_of_not_gt h).trans (mono hu))]
      change HasDerivWithinAt _ (if A t < 2*q then _ else _) _ _
      simp only [h,ite_false]
      exact (hasDerivWithinAt_const t (Ici t) (exp (2*q))).congr eq (eq (Set.mem_Ici.mpr le_rfl))
  · intro a b
    have i := (ca.rexp.mul ((continuous_const (y := rate)).mul hf)).intervalIntegrable (μ := volume) a b
    apply intervalIntegrable_iff.mpr
    exact i.def'.indicator (measurableSet_lt ca.measurable measurable_const)

theorem occupationSpeed_prefix (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ u, 0 ≤ f u)
    (rate q : ℝ) (hr : 0 ≤ rate) (a b : ℝ) :
    (∫ u in a..b, occupationSpeed f rate q u) = occupationWeight f rate q b-occupationWeight f rate q a := by
  obtain ⟨d,i⟩ := occupationSpeed_data f hf hp rate q hr
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right (continuous_occupationWeight f hf rate q).continuousOn
    (fun x _ ↦ (d x).mono Ioi_subset_Ici_self) (i a b)

/-- Product identity derived from an unweighted decomposition V=L+M.
The rough remainder enters only through its finite-variation integration by parts. -/
theorem forward_clipped_product (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ u, 0 ≤ f u)
    (rate q : ℝ) (hr : 0 ≤ rate) (a b : ℝ) (V L D M : ℝ → ℝ)
    (cL : ContinuousOn L (uIcc a b)) (hd : ∀ u ∈ Ioo (min a b) (max a b), HasDerivWithinAt L (D u) (Ioi u) u)
    (iD : IntervalIntegrable D volume a b) (cM : ContinuousOn M (uIcc a b))
    (dec : ∀ u ∈ (uIcc a b), V u = L u+M u) :
    let W := occupationWeight f rate q
    let w := occupationSpeed f rate q
    W b*V b-W a*V a =
      (∫ u in a..b, W u*D u+w u*V u) + (W b*M b-W a*M a-(∫ u in a..b, w u*M u)) := by
  intro W w
  obtain ⟨dw,iw⟩ := occupationSpeed_data f hf hp rate q hr
  have cW := continuous_occupationWeight f hf rate q
  have product := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right cW.continuousOn cL
    (fun x _ ↦ (dw x).mono Ioi_subset_Ici_self) hd (iw a b) iD
  have part : IntervalIntegrable (fun u ↦ w u*L u+W u*D u) volume a b :=
    ((iw a b).mul_continuousOn cL).add (iD.continuousOn_mul cW.continuousOn)
  have eq := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) (f := fun u ↦ W u*D u+w u*V u)
    (g := fun u ↦ (w u*L u+W u*D u)+w u*M u) (fun u hu ↦ by dsimp only; rw [dec u hu]; ring)
  rw [eq]
  rw [intervalIntegral.integral_add part ((iw a b).mul_continuousOn cM),product,dec a left_mem_uIcc,dec b right_mem_uIcc]
  ring

end SqrtDiffusion.November
