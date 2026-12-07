import SqrtDiffusion.November.PersistenceConeCalibration
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def startCornerA (H : ℝ) (i : Bool×Bool) := if i.1 then 8*H else 0
def startCornerC (H : ℝ) (i : Bool×Bool) := if i.2 then 16*H^2 else -(16*H^2)

def startCornerSigned (π₀ : Measure E) [IsProbabilityMeasure π₀] (s a c : ℝ) (z x : E) : ℝ :=
  let U := posteriorFluctuation π₀ s z x
  let C := operatorTrace (posteriorCovariance π₀ s z)
  a*(⟪z-exp s • x,U⟫_ℝ+C)+c*(‖U‖^2-C)

def startCornerIntegral (π₀ : Measure E) [IsProbabilityMeasure π₀] (s H p : ℝ) (i : Bool×Bool) (z : E) : ℝ≥0∞ :=
  ∫⁻ x,ENNReal.ofReal (exp (p*startCornerSigned π₀ s (startCornerA H i) (startCornerC H i) z x)) ∂posterior π₀ s z

theorem measurable_startCorner (π₀ : Measure E) [IsProbabilityMeasure π₀] (s a c : ℝ) :
    Measurable (fun v : E×E => startCornerSigned π₀ s a c v.1 v.2) := by
  have mU : Measurable (fun v : E×E => posteriorFluctuation π₀ s v.1 v.2) := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun v : E×E => ((s,v.1),v.2)) by fun_prop) using 1
    rfl
  have mt : Measurable (fun v : E×E => operatorTrace (posteriorCovariance π₀ s v.1)) := by
    convert (measurable_trace_posteriorCovariance π₀).comp (show Measurable (fun v : E×E => (s,v.1)) by fun_prop) using 1
    rfl
  dsimp only [startCornerSigned];fun_prop (disch := assumption)

theorem measurable_startCornerIntegral (π₀ : Measure E) [IsProbabilityMeasure π₀] (s H p : ℝ) (i : Bool×Bool) :
    Measurable (startCornerIntegral π₀ s H p i) := by
  have mf := ((measurable_startCorner π₀ s (startCornerA H i) (startCornerC H i)).const_mul p).exp.ennreal_ofReal
  exact mf.lintegral_kernel_prod_right' (κ:=posterior π₀ s)

/-- All far times and both signs are bounded by the same four physical
posterior tests. Their coefficients do not depend on the spatial start. -/
theorem persistence_zero_far_majorant (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s p : ℝ) (hp : 0≤p) (z : E) {H γ τ₀ : ℝ} (hH : H≤1/16) (hg : γ∈Icc 0 (1/100:ℝ))
    (hτ : τ₀∈Icc 0 H) {t : ℂ} (ht : t∈startPicardDomain H γ τ₀) (long : 12*γ*τ₀<‖t‖) :
    ENNReal.ofReal (exp (startPicardPotential π₀ s p z t 0))≤
      1+∑ i,startCornerIntegral π₀ s H p i z := by
  classical
  let ν := posterior π₀ s z
  let B := fun x => startPicardExponent π₀ s z t 0 x
  let f := fun x => exp (p*((B x).re+|(B x).im|))
  let g := fun (i : Bool×Bool) x => ENNReal.ofReal (exp (p*startCornerSigned π₀ s (startCornerA H i) (startCornerC H i) z x))
  have mg i : Measurable (g i) := by
    have m := measurable_startCorner π₀ s (startCornerA H i) (startCornerC H i)
    have mx : Measurable (fun x => startCornerSigned π₀ s (startCornerA H i) (startCornerC H i) z x) := by
      convert m.comp (show Measurable (fun x : E => (z,x)) by fun_prop) using 1
      rfl
    exact (mx.const_mul p).exp.ennreal_ofReal
  have dom x : ENNReal.ofReal (f x)≤∑ i,g i x := by
    let σ : ℝ := if 0≤(B x).im then 1 else -1
    have hs : σ∈({-1,1}:Finset ℝ) := by dsimp [σ];split <;> simp
    have si : (B x).re+|(B x).im|=transportSign σ (B x) := by
      by_cases h : 0≤(B x).im <;> simp [σ,transportSign,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
    obtain ⟨a0,ab,cb⟩ := (persistence_cone_bounds hH hg hτ ht).2 long σ hs
    let a := transportSign σ (Complex.exp t-1)
    let c := -transportSign σ ((Complex.exp t-1)^2)/2
    let U := posteriorFluctuation π₀ s z x
    let C := operatorTrace (posteriorCovariance π₀ s z)
    let X := ⟪z-exp s • x,U⟫_ℝ+C
    let Q := ‖U‖^2-C
    let i : Bool×Bool := (decide (0≤X),decide (0≤Q))
    have aa : a*X≤startCornerA H i*X := by
      by_cases h : 0≤X
      · simpa [i,startCornerA,h] using mul_le_mul_of_nonneg_right ab h
      · simpa [i,startCornerA,h] using mul_nonpos_of_nonneg_of_nonpos a0 (le_of_not_ge h)
    have cc : c*Q≤startCornerC H i*Q := by
      by_cases h : 0≤Q
      · simpa [i,startCornerC,h] using mul_le_mul_of_nonneg_right (abs_le.mp cb).2 h
      · simpa [i,startCornerC,h] using mul_le_mul_of_nonpos_right (abs_le.mp cb).1 (le_of_not_ge h)
    apply le_trans _ (Finset.single_le_sum (f:=fun j => g j x) (fun _ _ => zero_le) (Finset.mem_univ i))
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hp
    rw [si]
    exact (transport_zero_exponent π₀ s z x t σ).trans_le (add_le_add aa cc)
  by_cases fi : Integrable f ν
  · by_cases pos : 0<∫ x,f x ∂ν
    · change ENNReal.ofReal (exp (log (∫ x,f x ∂ν)))≤_
      rw [exp_log pos,ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ (fun _ => (exp_pos _).le))]
      apply le_trans _ le_add_self
      apply (lintegral_mono dom).trans_eq
      exact lintegral_finsetSum _ (fun i _ => mg i)
    · change ENNReal.ofReal (exp (log (∫ x,f x ∂ν)))≤_
      rw [show (∫ x,f x ∂ν)=0 from le_antisymm (le_of_not_gt pos) (integral_nonneg fun _ => (exp_pos _).le)]
      simp
  · change ENNReal.ofReal (exp (log (∫ x,f x ∂ν)))≤_
    simp [integral_undef fi]
end SqrtDiffusion.November
