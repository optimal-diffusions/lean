import DiffusionLower.CurrentManuscript.TailEnergyAnalytic

/-! The energy bound for the two literal smoothed scalar prior densities and their exact scores. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript
open Revision20261203

private theorem log_score_ratio {g L : ℝ → ℝ} (hg : ∀ x, 0 < g x) (hL : ∀ x, 0 < L x)
    (hgd : Differentiable ℝ g) {x q : ℝ} (hLd : HasDerivAt L q x) :
    deriv (fun z => Real.log (g z*L z)) x-deriv (fun z => Real.log (g z)) x=q/L x := by
  have he : (fun z => Real.log (g z*L z)) = fun z => Real.log (g z)+Real.log (L z) :=
    funext fun z => Real.log_mul (hg z).ne' (hL z).ne'
  have hd := ((hgd x).hasDerivAt.log (hg x).ne').add (hLd.log (hL x).ne')
  change HasDerivAt (fun z => Real.log (g z)+Real.log (L z))
    (deriv g x/g x+q/L x) x at hd
  rw [he,hd.deriv,
    ((hgd x).hasDerivAt.log (hg x).ne').deriv]
  ring

theorem tail_scalar_common_energy {a R ell β t h : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (ht : 0 < t) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    let P := currentTailScalarLaw a R ell β 1
    let Q := currentTailScalarLaw a R ell β (1+h)
    let energy := fun x => t*compactHeatDensity Q 1 t x*
      (deriv (fun z => Real.log (compactHeatDensity Q 1 t z)) x-
        deriv (fun z => Real.log (compactHeatDensity P 1 t z)) x)^2
    Integrable energy ∧ (∫ x, energy x) ≤ 5*h^2*(β/Real.log (R/a)) := by
  dsimp only
  let k := fun x => tailHeatMoment (tailCoreLaw a R ell) t (fun _ => 1) x
  let F := fun x => β*tailHeatMoment (tailReciprocalLaw a R) t (fun _ => 1) x
  let g := fun x => (1-β)*k x+F x
  let α := fun x => F x/g x
  let L := fun x => ambientRatio β h (α x)
  let := isProbabilityMeasure_tailCoreLaw haR hell
  let := isProbabilityMeasure_tailReciprocalLaw ha haR
  have hk (x : ℝ) : 0 < k x := tailHeatMoment_positive _ ht x
  have hF (x : ℝ) : 0 < F x := mul_pos hβ (tailHeatMoment_positive _ ht x)
  have hg (x : ℝ) : 0 < g x := add_pos (mul_pos (by linarith) (hk x)) (hF x)
  have hα (x : ℝ) : 0 ≤ α x := div_nonneg (hF x).le (hg x).le
  have hL (x : ℝ) : 0 < L x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (ambientRatio_ge_half hβ.le (by linarith) hh hh' (hα x))
  have h1core : Integrable id (tailCoreLaw a R ell) := (tailCoreLaw_integral haR hell continuous_id).1
  have h1tail : Integrable id (tailReciprocalLaw a R) :=
    (compact_tail_prior_integral ha haR.le
      (inv_nonneg.mpr (Real.log_pos ((one_lt_div ha).mpr haR)).le) continuous_id).1
  have hkd : Differentiable ℝ k := fun x =>
    (tailHeatMoment_density_hasDerivAt _ ht h1core x).differentiableAt
  have hFd : Differentiable ℝ F := fun x =>
    ((tailHeatMoment_density_hasDerivAt _ ht h1tail x).const_mul β).differentiableAt
  have hgd : Differentiable ℝ g := (hkd.const_mul (1-β)).add hFd
  have hαd : Differentiable ℝ α := hFd.div hgd (fun x => (hg x).ne')
  have hLd (x : ℝ) : HasDerivAt L (h*deriv α x/(1-β)) x :=
    ((((hαd x).hasDerivAt.sub_const β).const_mul h).div_const (1-β)).const_add 1
  have hP : (fun x => compactHeatDensity (currentTailScalarLaw a R ell β 1) 1 t x)=g := by
    funext x
    rw [compactHeatDensity_eq_tailHeatMoment _ ht,tailHeatMoment_mixture ha haR hell hβ.le hβ'
      (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2) continuous_const]
    simp only [one_mul]
    rfl
  have hQ : (fun x => compactHeatDensity (currentTailScalarLaw a R ell β (1+h)) 1 t x)=
      fun x => g x*L x := by
    funext x
    rw [compactHeatDensity_eq_tailHeatMoment _ ht,tailHeatMoment_mixture ha haR hell hβ.le hβ'
      (by linarith : (1:ℝ) ≤ 1+h) (by linarith : 1+h ≤ (2:ℝ)) continuous_const]
    have hg0 := (hg x).ne'
    have hb0 : 1-β ≠ 0 := by linarith
    dsimp only [g,F] at hg0
    dsimp only [L,α,g,F,ambientRatio]
    field_simp [hg0,hb0]
    ring
  have hscore (x : ℝ) :
      deriv (fun z => Real.log (compactHeatDensity (currentTailScalarLaw a R ell β (1+h)) 1 t z)) x-
        deriv (fun z => Real.log (compactHeatDensity (currentTailScalarLaw a R ell β 1) 1 t z)) x =
      h*deriv α x/((1-β)*L x) := by
    change deriv (Real.log ∘ (fun z => compactHeatDensity (currentTailScalarLaw a R ell β (1+h)) 1 t z)) x-
      deriv (Real.log ∘ (fun z => compactHeatDensity (currentTailScalarLaw a R ell β 1) 1 t z)) x = _
    rw [hQ,hP]
    change deriv (fun z => Real.log (g z*L z)) x-deriv (fun z => Real.log (g z)) x = _
    rw [log_score_ratio hg hL hgd (hLd x)]
    rw [div_div]
  have he : (fun x => t*compactHeatDensity (currentTailScalarLaw a R ell β (1+h)) 1 t x*
      (deriv (fun z => Real.log (compactHeatDensity (currentTailScalarLaw a R ell β (1+h)) 1 t z)) x-
        deriv (fun z => Real.log (compactHeatDensity (currentTailScalarLaw a R ell β 1) 1 t z)) x)^2) =
      fun x => t*g x*L x*(h*deriv α x/((1-β)*L x))^2 := by
    funext x
    rw [hscore]
    have hqx := congrFun hQ x
    rw [hqx]
    ring
  rw [he]
  exact tail_common_energy_analytic ha haR hell hella hβ hβ' ht hh hh'

end DiffusionLower.CurrentManuscript
