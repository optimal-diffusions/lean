import DiffusionLower.CurrentManuscript.TailHeatBounds
import DiffusionLower.Revision20261203.LogUniformEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The common-score energy bound with all analytic suppliers instantiated by the current laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem tailHeatMoment_density_hasDerivAt (μ : Measure ℝ) {t : ℝ}
    (ht : 0 < t) (h1 : Integrable id μ) (x : ℝ) [IsFiniteMeasure μ] :
    HasDerivAt (fun z => tailHeatMoment μ t (fun _ => 1) z)
      ((-x/t)*tailHeatMoment μ t (fun _ => 1) x+(1/t)*tailHeatMoment μ t id x) x := by
  have he : (fun y : ℝ => y*1) = id := by funext y; simp
  have h1' : Integrable (fun y : ℝ => y*1) μ := by rw [he]; exact h1
  have hh := tailHeatMoment_hasDerivAt ht (integrable_const (1:ℝ)) h1' x
  rw [he] at hh
  exact hh

theorem tail_common_energy_analytic {a R ell β t h : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (ht : 0 < t) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    let k := fun x => tailHeatMoment (tailCoreLaw a R ell) t (fun _ => 1) x
    let F := fun x => β*tailHeatMoment (tailReciprocalLaw a R) t (fun _ => 1) x
    let g := fun x => (1-β)*k x+F x
    let α := fun x => F x/g x
    let energy := fun x => t*g x*ambientRatio β h (α x)*
      (h*deriv α x/((1-β)*ambientRatio β h (α x)))^2
    Integrable energy ∧ (∫ x, energy x) ≤ 5*h^2*(β/Real.log (R/a)) := by
  dsimp only
  let k := fun x => tailHeatMoment (tailCoreLaw a R ell) t (fun _ => 1) x
  let F := fun x => β*tailHeatMoment (tailReciprocalLaw a R) t (fun _ => 1) x
  let M := fun x => tailHeatMoment (tailCoreLaw a R ell) t id x
  let N := fun x => β*tailHeatMoment (tailReciprocalLaw a R) t id x
  let g := fun x => (1-β)*k x+F x
  let α := fun x => F x/g x
  let gap := fun x => (N x-F x*M x/k x)/t
  let := isProbabilityMeasure_tailCoreLaw haR hell
  let := isProbabilityMeasure_tailReciprocalLaw ha haR
  have hk (x : ℝ) : 0 < k x := tailHeatMoment_positive _ ht x
  have hF (x : ℝ) : 0 < F x := mul_pos hβ (tailHeatMoment_positive _ ht x)
  have hg (x : ℝ) : 0 < g x := add_pos (mul_pos (by linarith) (hk x)) (hF x)
  have hM (x : ℝ) : 0 ≤ M x := tailHeatMoment_core_first_nonneg ha haR hell ht x
  have hcross (x : ℝ) : F x*M x ≤ N x*k x := by
    have hc := mul_le_mul_of_nonneg_left (tailHeatMoment_mean_cross (t := t) (x := x) ha haR hell hella) hβ.le
    dsimp only [F,M,N,k]
    nlinarith [hc]
  have hgap0 (x : ℝ) : 0 ≤ gap x := by
    apply div_nonneg _ ht.le
    exact sub_nonneg.mpr ((div_le_iff₀ (hk x)).mpr (hcross x))
  have hgap (x : ℝ) : t*gap x ≤ β/Real.log (R/a) := by
    have hN := mul_le_mul_of_nonneg_left (tailHeatMoment_tail_first_le ha haR ht x) hβ.le
    have hsub : N x-F x*M x/k x ≤ N x := sub_le_self _
      (div_nonneg (mul_nonneg (hF x).le (hM x)) (hk x).le)
    have hfac : t*gap x=N x-F x*M x/k x := by dsimp [gap]; field_simp
    rw [hfac]
    exact hsub.trans (by simpa only [div_eq_mul_inv] using hN)
  have h1core : Integrable id (tailCoreLaw a R ell) := (tailCoreLaw_integral haR hell continuous_id).1
  have h1tail : Integrable id (tailReciprocalLaw a R) :=
    (compact_tail_prior_integral ha haR.le
      (inv_nonneg.mpr (Real.log_pos ((one_lt_div ha).mpr haR)).le) continuous_id).1
  have hdk (x : ℝ) : HasDerivAt k ((-x/t)*k x+(1/t)*M x) x :=
    tailHeatMoment_density_hasDerivAt _ ht h1core x
  have hdF (x : ℝ) : HasDerivAt F (β*((-x/t)*tailHeatMoment (tailReciprocalLaw a R) t (fun _ => 1) x+
      (1/t)*tailHeatMoment (tailReciprocalLaw a R) t id x)) x :=
    (tailHeatMoment_density_hasDerivAt _ ht h1tail x).const_mul β
  have hdα (x : ℝ) : HasDerivAt α (deriv α x) x :=
    ((hdF x).div (((hdk x).const_mul (1-β)).add (hdF x)) (hg x).ne').differentiableAt.hasDerivAt
  have hm0 (x : ℝ) : 0 ≤ α x := div_nonneg (hF x).le (hg x).le
  have hm1 (x : ℝ) : α x ≤ 1 := by
    apply (div_le_one (hg x)).mpr
    change F x ≤ (1-β)*k x+F x
    nlinarith [hk x]
  have hid (x : ℝ) : g x*deriv α x=(1-α x)*gap x := by
    have hp := posterior_hasDerivAt (hdF x) (hdk x) (hg x).ne'
    have he : deriv α x = (1-β)*
        ((β*((-x/t)*tailHeatMoment (tailReciprocalLaw a R) t (fun _ => 1) x+
          (1/t)*tailHeatMoment (tailReciprocalLaw a R) t id x))*k x-
          F x*((-x/t)*k x+(1/t)*M x))/(g x)^2 := hp.deriv
    rw [he]
    have hg0 := (hg x).ne'
    dsimp only [g,F] at hg0
    dsimp only [α,gap,F,N,g]
    field_simp [hg0,(hk x).ne',ht.ne']
    ring
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x =>
    (((hdk x).const_mul (1-β)).add (hdF x)).continuousAt
  exact ambient_changed_mass_integrated_score ht
    (div_nonneg hβ.le (Real.log_pos ((one_lt_div ha).mpr haR)).le) hβ.le (by linarith)
    hh hh' hg hm0 hm1 hdα hgap0 hgap hid hgc.aestronglyMeasurable
    (measurable_deriv α).aestronglyMeasurable

end DiffusionLower.CurrentManuscript
