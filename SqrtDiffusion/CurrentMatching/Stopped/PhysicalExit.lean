import SqrtDiffusion.CurrentMatching.Stopped.Prefix
import SqrtDiffusion.Diffusion.CanonicalLocalBounds

/-! Exits are taken in the original physical state x+sqrt(2 eta) w,
with the printed center and radius, before any normalization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3General
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def physicalize (eta : ℝ) (x : EuclideanSpace ℝ ι) (omega : H × VectorPath a b ι) : H × VectorPath a b ι :=
  (omega.1,ContinuousMap.const _ x+Real.sqrt (2*eta) • omega.2)

theorem measurable_physicalize (eta : ℝ) (x : EuclideanSpace ℝ ι) :
    Measurable (physicalize (H:=H) (a:=a) (b:=b) eta x) :=
  measurable_fst.prodMk (measurable_const.add (measurable_snd.const_smul (Real.sqrt (2*eta))))

def physicalExit (hab : a≤b) (eta : ℝ) (x : EuclideanSpace ℝ ι) (R : ℝ) :
    H × VectorPath a b ι → WithTop (Icc a b) := canonicalSpatialExit hab R ∘ physicalize eta x

theorem isStoppingTime_physicalExit (hab : a≤b) (eta : ℝ) (x : EuclideanSpace ℝ ι)
    {R : ℝ} (hR : 0<R) : IsStoppingTime (brownianHistoryFiltration (H:=H) hab) (physicalExit hab eta x R) := by
  intro t
  let : MeasurableSpace (H × VectorPath a b ι):=brownianHistoryFiltration hab t
  have hm : Measurable[brownianHistoryFiltration hab t]
      (fun omega : H × VectorPath a b ι => ContinuousMap.const (Icc a t.val) x+
        Real.sqrt (2*eta) • vectorPast (a:=a) t.property.2 omega.2) :=
    measurable_const.add (((measurable_prefixObservation_at hab t).snd).const_smul (Real.sqrt (2*eta)))
  convert measurableSet_le measurable_const hm.norm using 1
  ext omega
  exact canonicalSpatialExit_le_iff hab hR t (physicalize eta x omega)

omit [MeasurableSpace H] in
theorem physicalExit_before (hab : a≤b) (eta : ℝ) (x : EuclideanSpace ℝ ι)
    {R : ℝ} (hR : 0<R) (t : Icc a b) (omega : H × VectorPath a b ι)
    (ht : (t : WithTop (Icc a b))<physicalExit hab eta x R omega) :
    ‖x+Real.sqrt (2*eta) • omega.2 t‖<R :=
  canonicalSpatialExit_before hab hR t (physicalize eta x omega) ht

/-- The common bound uses the physical ball R, rather than a zero-centered
ball R in normalized Brownian coordinates. -/
theorem physical_stop_drift_bound {h eta : ℝ} (hh : 0≤h)
    (x : EuclideanSpace ℝ ι) {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsLocallyBoundedDrift h f) {R : ℝ} (hR : 0<R) :
    ∃ K : ℝ,0≤K ∧ ∀ t omega,
      ‖stopCoeff (physicalExit (H:=Unit) hh eta x R) (canonicalDriftCoefficient eta x f) t omega‖≤K := by
  classical
  obtain ⟨C,hC,hBound⟩:=hf.bound_on_ball R
  refine ⟨|(Real.sqrt (2*eta))⁻¹| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro t omega
  unfold stopCoeff
  split_ifs with ht
  · simpa only [norm_zero] using mul_nonneg (abs_nonneg ((Real.sqrt (2*eta))⁻¹)) hC
  · have hInside:=(physicalExit_before hh eta x hR t omega (lt_of_not_ge ht)).le
    change ‖(Real.sqrt (2*eta))⁻¹ • f t (x+Real.sqrt (2*eta) • omega.2 t)‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hBound t _ hInside) (abs_nonneg _)

end SqrtDiffusion.CurrentMatching.Stopped
