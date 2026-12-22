import DiffusionLower.Revision20261203.CompactGaussianScore
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Physical score normalization for the compact Gaussian pair

The standardized bounds are converted back to actual variance t and
normalization t E|score error|². The log-uniform span is invariant under
the rescaling [a,B]=sqrt(δ/t)[r,R].
-/

open MeasureTheory

namespace DiffusionLower.Revision20261203

/-- A density dilated by a positive scale s. -/
noncomputable def compactDilateDensity (p : ℝ → ℝ) (s x : ℝ) : ℝ := p (x/s) / s

theorem compact_dilated_log_score {p : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hp : ∀ x, 0 < p x) (hDiff : Differentiable ℝ p) (x : ℝ) :
    deriv (fun u => Real.log (compactDilateDensity p s u)) x =
      deriv (fun z => Real.log (p z)) (x/s) / s := by
  have hEq : (fun u => Real.log (compactDilateDensity p s u)) =
      fun u => Real.log (p (u/s)) - Real.log s := by
    funext u
    exact Real.log_div (hp _).ne' hs.ne'
  have hLog := ((hDiff (x/s)).hasDerivAt).log (hp _).ne'
  have hD : HasDerivAt (fun z => Real.log (p z))
      (deriv (fun z => Real.log (p z)) (x/s)) (x/s) := hLog.congr_deriv hLog.deriv.symm
  have hx : HasDerivAt (fun u : ℝ => u/s) (1/s) x := by
    simpa only [id_eq] using (hasDerivAt_id x).div_const s
  have hDD := (hD.comp x hx).sub_const (Real.log s)
  rw [hEq]
  simpa only [Function.comp_apply, div_eq_mul_inv, one_div, one_mul] using hDD.deriv

theorem compactChanged_pos {a B b β h : ℝ} (ha : 0 < a) (hab : a ≤ B)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hh : 0 ≤ h) (x : ℝ) :
    0 < compactChanged a B b β h x := by
  rw [compactChanged_ratio ha hab hb hβ1]
  have hm := (compactPosterior_bounds ha hab hb hβ1 x).1
  exact mul_pos (compactBase_pos ha hab hb hβ1 x) (div_pos (by positivity) (by positivity))

theorem compactChanged_differentiable {a B b β h : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    Differentiable ℝ (compactChanged a B b β h) := by
  intro x
  exact ((((compactNormal_hasDerivAt x).const_mul (1-β)).fun_add
    ((compactTail_hasDerivAt (b := b) ha hab x).const_mul (1+h))).div_const
      (1+h*β)).differentiableAt

/-- At any positive variance t, the positive Gaussian score discrepancy,
in physical x units, has normalized squared error at most h² b. -/
theorem compact_physical_integrated_score {a B b β h t : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hh : 0 ≤ h) (ht : 0 < t) :
    let p := compactDilateDensity (compactBase a B b β) (Real.sqrt t)
    let q := compactDilateDensity (compactChanged a B b β h) (Real.sqrt t)
    let energy := fun x => t * q x *
      (deriv (fun y => Real.log (q y)) x - deriv (fun y => Real.log (p y)) x)^2
    Integrable energy ∧ (∫ x, energy x) ≤ h^2*b := by
  let s := Real.sqrt t
  let p := compactBase a B b β
  let q := compactChanged a B b β h
  let f := fun z => q z *
    (deriv (fun y => Real.log (q y)) z - deriv (fun y => Real.log (p y)) z)^2
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have htS : s^2=t := Real.sq_sqrt ht.le
  have hp0 : ∀ x, 0 < p x := compactBase_pos ha hab hb hβ1
  have hq0 : ∀ x, 0 < q x := compactChanged_pos ha hab hb hβ0 hβ1 hh
  have hpD : Differentiable ℝ p := fun x =>
    (compactBase_hasDerivAt ha hab x).differentiableAt
  have hqD : Differentiable ℝ q := compactChanged_differentiable ha hab
  have he : (fun x => t * compactDilateDensity q s x *
      (deriv (fun y => Real.log (compactDilateDensity q s y)) x -
        deriv (fun y => Real.log (compactDilateDensity p s y)) x)^2) =
          fun x => (1/s) * f (x/s) := by
    funext x
    rw [compact_dilated_log_score hs hq0 hqD, compact_dilated_log_score hs hp0 hpD]
    unfold compactDilateDensity f
    rw [← htS]
    field_simp [hs.ne']
  let e := fun x => t * compactDilateDensity q s x *
      (deriv (fun y => Real.log (compactDilateDensity q s y)) x -
        deriv (fun y => Real.log (compactDilateDensity p s y)) x)^2
  change Integrable e ∧ (∫ x, e x) ≤ h^2*b
  have he' : e = fun x => (1/s)*f (x/s) := he
  rw [he']
  obtain ⟨hI, hU⟩ := compact_gaussian_integrated_score ha hab hb hβ0 hβ1 hh
  have hi : Integrable (fun x => f (x/s)) := (integrable_comp_div_iff f hs.ne').2 hI
  refine ⟨hi.const_mul _, ?_⟩
  change (∫ x, (1/s) * f (x/s)) ≤ _
  rw [integral_const_mul, Measure.integral_comp_div f s, abs_of_pos hs, smul_eq_mul]
  have hEq : (1/s) * (s * ∫ x, f x) = ∫ x, f x := by
    field_simp [hs.ne']
  rwa [hEq]

/-- The actual standardized noise-time rescaling maintains the support
ordering and original logarithmic coefficient. -/
theorem compact_interval_rescaled {r R δ t : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hδ : 0 < δ) (hδt : δ ≤ t) :
    let c := Real.sqrt (δ/t)
    0 < c*r ∧ c*r ≤ c*R ∧ c ≤ 1 ∧ Real.log ((c*R)/(c*r)) = Real.log (R/r) := by
  let c := Real.sqrt (δ/t)
  have ht : 0 < t := hδ.trans_le hδt
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hδ ht)
  have hc1 : c ≤ 1 := by
    have H := Real.sqrt_le_sqrt ((div_le_iff₀ ht).2 (by simpa using hδt) : δ/t ≤ (1:ℝ))
    simpa [c] using H
  refine ⟨mul_pos hc hr, mul_le_mul_of_nonneg_left hrR hc.le, hc1, ?_⟩
  rw [mul_div_mul_left _ _ hc.ne']

end DiffusionLower.Revision20261203
