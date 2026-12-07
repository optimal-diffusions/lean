import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar beta/gamma transformations

Adapted from OpenAI `openai/math`, commit
`1581d4cbdd69a0faf34b2089614fe2a814316a6a`, file
`lean/OAI/Probability/Subsphere/Mixture/BetaTheory.lean`, scalar portions
lines 264–334, 347–462, 470–523 and 786–843.
Upstream Git blob: `bd4187b96f492276179d2a7f0ab888c819b5f3db`.
Released under Apache-2.0; see `Upstream/LICENSE.openai-math`.
Changes: isolate the scalar slice, replace broad/unrelated imports by the
pinned Mathlib closure, and use the project namespace. No geometric code
or additional upstream dependency is imported.
-/

open MeasureTheory ProbabilityTheory Set Module
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

def betaSplit (z : ℝ × ℝ) : ℝ × ℝ := (z.1*z.2,(1-z.1)*z.2)
def betaJoin (z : ℝ × ℝ) : ℝ × ℝ := (z.1/(z.1+z.2),z.1+z.2)
def betaDomain : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
def gammaDomain : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)

def betaSplitDeriv (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1-z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma betaSplitDeriv_apply (z h : ℝ × ℝ) : betaSplitDeriv z h =
    (z.2*h.1+z.1*h.2, -z.2*h.1+(1-z.1)*h.2) := rfl

lemma betaSplit_hasFDeriv (z : ℝ × ℝ) : HasFDerivAt betaSplit (betaSplitDeriv z) z := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h2 := ((hasFDerivAt_const (1 : ℝ) z).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hd : (z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1-z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • (0 - ContinuousLinearMap.fst ℝ ℝ ℝ)) =
      betaSplitDeriv z := by
    ext <;> simp [betaSplitDeriv_apply]
  rw [← hd]
  exact h1.prodMk h2

lemma betaSplit_det (z : ℝ × ℝ) : (betaSplitDeriv z).det = z.2 := by
  change LinearMap.det (betaSplitDeriv z).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
  have he : LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
      (betaSplitDeriv z).toLinearMap = !![z.2,z.1;-z.2,1-z.1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply,betaSplitDeriv_apply,
      Basis.coe_finTwoProd_repr]
  rw [he,Matrix.det_fin_two_of]
  ring

lemma betaJoin_split {z : ℝ × ℝ} (hz : z ∈ betaDomain) : betaJoin (betaSplit z) = z := by
  have hr : z.2 ≠ 0 := ne_of_gt hz.2
  ext <;> simp only [betaSplit,betaJoin]
  · have he : z.1*z.2+(1-z.1)*z.2 = z.2 := by ring
    rw [he,mul_div_cancel_right₀ _ hr]
  · ring

lemma betaSplit_join {z : ℝ × ℝ} (hz : z ∈ gammaDomain) : betaSplit (betaJoin z) = z := by
  have hr : z.1+z.2 ≠ 0 := ne_of_gt (add_pos hz.1 hz.2)
  ext <;> simp only [betaSplit,betaJoin] <;> field_simp
  ring

lemma betaSplit_image : betaSplit '' betaDomain = gammaDomain := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨mul_pos hw.1.1 hw.2,mul_pos (sub_pos.mpr hw.1.2) hw.2⟩
  · intro hz
    refine ⟨betaJoin z,?_,betaSplit_join hz⟩
    have hr : 0 < z.1 + z.2 := add_pos hz.1 hz.2
    exact ⟨⟨div_pos hz.1 hr,(div_lt_one hr).2 (by linarith [show 0 < z.2 from hz.2])⟩,hr⟩

lemma betaSplit_inj : InjOn betaSplit betaDomain := by
  intro x hx y hy h
  rw [← betaJoin_split hx,← betaJoin_split hy,h]

lemma lintegral_betaSplit (f : (ℝ × ℝ) → ℝ≥0∞) :
    (∫⁻ z in gammaDomain, f z) =
      ∫⁻ z in betaDomain, ENNReal.ofReal z.2 * f (betaSplit z) := by
  rw [← betaSplit_image]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioo.prod measurableSet_Ioi)
    (fun z _ => (betaSplit_hasFDeriv z).hasFDerivWithinAt) betaSplit_inj]
  apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi)
  intro z hz
  dsimp only
  rw [betaSplit_det,abs_of_pos hz.2]

lemma gammaPDF_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal
lemma betaPDF_measurable (a b : ℝ) : Measurable (betaPDF a b) :=
  (measurable_betaPDFReal a b).ennreal_ofReal

lemma gamma_beta_density {a b q r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ENNReal.ofReal r * (gammaPDF a 1 (q*r) * gammaPDF b 1 ((1-q)*r)) =
      betaPDF a b q * gammaPDF (a+b) 1 r := by
  change 0 < q ∧ q < 1 at hq
  have hq0 : 0 < q := hq.1
  have hq1 : 0 < 1-q := sub_pos.mpr hq.2
  have hbeta : 0 < beta a b := beta_pos ha hb
  have hga := (Real.Gamma_pos_of_pos ha).ne'
  have hgb := (Real.Gamma_pos_of_pos hb).ne'
  have hg := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hp : r * r^(a-1) * r^(b-1) = r^(a+b-1) := by
    calc
      _ = r^(1 : ℝ) * r^(a-1) * r^(b-1) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hr,← Real.rpow_add hr]
        congr 1
        ring
  have he : Real.exp (-(q*r)) * Real.exp (-((1-q)*r)) = Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [gammaPDF_of_nonneg (mul_pos hq0 hr).le,
    gammaPDF_of_nonneg (mul_pos hq1 hr).le,gammaPDF_of_nonneg hr.le,
    betaPDF,betaPDFReal,ite_eq_left hq,Real.one_rpow,one_mul]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow hq0.le hr.le,Real.mul_rpow hq1.le hr.le]
  calc
    _ = (1/Real.Gamma a / Real.Gamma b) * q^(a-1) * (1-q)^(b-1) *
      (r*r^(a-1)*r^(b-1)) * (Real.exp (-(q*r))*Real.exp (-((1-q)*r))) := by ring
    _ = _ := by
      rw [hp,he]
      unfold beta
      field_simp [hga,hgb,hg]

lemma lintegral_gamma_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) (a : ℝ) :
    (∫⁻ x, f x ∂gammaMeasure a 1) = ∫⁻ x in Ioi (0 : ℝ), gammaPDF a 1 x * f x := by
  rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul volume (gammaPDF_measurable _ _) hf,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  by_cases hp : 0 < x
  · simp [hp]
  · have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
    simp [hp,gammaPDF_of_neg hneg]

lemma gammaMeasure_restrict_density (a : ℝ) :
    gammaMeasure a 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF a 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_gamma_eq hf,lintegral_withDensity_eq_lintegral_mul _ (gammaPDF_measurable _ _) hf]
  rfl

lemma betaMeasure_restrict_density (a b : ℝ) :
    betaMeasure a b = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (betaPDF a b) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [betaMeasure,lintegral_withDensity_eq_lintegral_mul _ (betaPDF_measurable _ _) hf,
    lintegral_withDensity_eq_lintegral_mul _ (betaPDF_measurable _ _) hf,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases h : 0 < x ∧ x < 1
  · simp [h]
  · simp [Set.indicator,betaPDF,betaPDFReal,h]

lemma lintegral_gamma_prod {f : (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) (a b : ℝ) :
    (∫⁻ z, f z ∂(gammaMeasure a 1).prod (gammaMeasure b 1)) =
      ∫⁻ z in gammaDomain, (gammaPDF a 1 z.1 * gammaPDF b 1 z.2) * f z := by
  rw [gammaMeasure_restrict_density,gammaMeasure_restrict_density,
    prod_withDensity (gammaPDF_measurable _ _) (gammaPDF_measurable _ _),
    Measure.prod_restrict,← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : ℝ × ℝ => gammaPDF a 1 z.1 * gammaPDF b 1 z.2) from
        ((gammaPDF_measurable _ _).comp measurable_fst).mul
          ((gammaPDF_measurable _ _).comp measurable_snd)) hf]
  rfl

lemma lintegral_beta_gamma {f : (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) (a b c : ℝ) :
    (∫⁻ z, f z ∂(betaMeasure a b).prod (gammaMeasure c 1)) =
      ∫⁻ z in betaDomain, (betaPDF a b z.1 * gammaPDF c 1 z.2) * f z := by
  rw [betaMeasure_restrict_density,gammaMeasure_restrict_density,
    prod_withDensity (betaPDF_measurable _ _) (gammaPDF_measurable _ _),
    Measure.prod_restrict,← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : ℝ × ℝ => betaPDF a b z.1 * gammaPDF c 1 z.2) from
        ((betaPDF_measurable _ _).comp measurable_fst).mul
          ((gammaPDF_measurable _ _).comp measurable_snd)) hf]
  rfl

/-- The exact beta/gamma change of variables as a positive-measure identity. -/
lemma betaSplit_preserving {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving betaSplit ((betaMeasure a b).prod (gammaMeasure (a+b) 1))
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
  have hm : Measurable betaSplit := by unfold betaSplit; fun_prop
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm,lintegral_beta_gamma (f := fun z => f (betaSplit z)) (hf.comp hm),lintegral_gamma_prod hf,
    lintegral_betaSplit]
  apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi)
  intro z hz
  change (betaPDF a b z.1 * gammaPDF (a+b) 1 z.2) * f (betaSplit z) =
    ENNReal.ofReal z.2 * ((gammaPDF a 1 (z.1*z.2) * gammaPDF b 1 ((1-z.1)*z.2)) * f (betaSplit z))
  rw [← gamma_beta_density ha hb hz.1 hz.2,mul_assoc]


lemma gamma_ae_pos (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, 0 < x := by
  rw [gammaMeasure_restrict_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma beta_ae_mem (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Ioo (0 : ℝ) 1 := by
  rw [betaMeasure_restrict_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

lemma beta_gamma_ae_domain (a b c : ℝ) (hc : 0 < c) :
    ∀ᵐ z ∂(betaMeasure a b).prod (gammaMeasure c 1), z ∈ betaDomain := by
  let : IsProbabilityMeasure (gammaMeasure c 1) :=
    isProbabilityMeasure_gammaMeasure hc (by norm_num)
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioi)).2
  filter_upwards [beta_ae_mem a b] with x hx
  filter_upwards [gamma_ae_pos c] with y hy
  exact ⟨hx,hy⟩

lemma gamma_prod_ae_domain (a b : ℝ) (hb : 0 < b) :
    ∀ᵐ z ∂(gammaMeasure a 1).prod (gammaMeasure b 1), z ∈ gammaDomain := by
  let : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb (by norm_num)
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).2
  filter_upwards [gamma_ae_pos a] with x hx
  filter_upwards [gamma_ae_pos b] with y hy
  exact ⟨hx,hy⟩

lemma measurable_betaJoin : Measurable betaJoin := by unfold betaJoin; fun_prop

lemma betaJoin_preserving {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving betaJoin ((gammaMeasure a 1).prod (gammaMeasure b 1))
      ((betaMeasure a b).prod (gammaMeasure (a+b) 1)) := by
  refine ⟨measurable_betaJoin,?_⟩
  rw [← (betaSplit_preserving ha hb).map_eq,
    Measure.map_map measurable_betaJoin (by unfold betaSplit; fun_prop)]
  calc
    _ = Measure.map id ((betaMeasure a b).prod (gammaMeasure (a+b) 1)) := by
      apply Measure.map_congr
      filter_upwards [beta_gamma_ae_domain a b (a+b) (add_pos ha hb)] with z hz
      exact betaJoin_split hz
    _ = _ := Measure.map_id

lemma gamma_ratio_preserving {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1/(z.1+z.2))
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) (betaMeasure a b) := by
  let : IsProbabilityMeasure (gammaMeasure (a+b) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos ha hb) (by norm_num)
  exact measurePreserving_fst.comp
    (betaJoin_preserving ha hb)

lemma gamma_sum_preserving {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2)
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) (gammaMeasure (a+b) 1) := by
  let : IsProbabilityMeasure (gammaMeasure (a+b) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos ha hb) (by norm_num)
  let : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact measurePreserving_snd.comp
    (betaJoin_preserving ha hb)


lemma square_image_Ioi : (fun r : ℝ => r^2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact sq_pos_of_pos (show 0 < r from hr)
  · intro hx
    exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩

lemma square_inj_Ioi : InjOn (fun r : ℝ => r^2) (Ioi (0 : ℝ)) := by
  intro x hx y hy he
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  nlinarith

lemma lintegral_square (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0 : ℝ), f x) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2*r) * f (r^2) := by
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2*r| * f (r^2) := by
      simpa only [square_image_Ioi, Nat.cast_ofNat, show 2-1=1 by decide, pow_one, mul_one, id_eq] using
        (lintegral_image_eq_lintegral_abs_deriv_mul (f := fun r : ℝ => r^2)
          measurableSet_Ioi (fun r _ => ((hasDerivAt_id r).pow 2).hasDerivWithinAt)
          square_inj_Ioi f)
    _ = _ := ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [abs_of_pos (mul_pos (by norm_num) hr)]

lemma gamma_square_density {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2*r) * gammaPDF ((d : ℝ)/2) 1 (r^2) =
      ENNReal.ofReal (2/Real.Gamma ((d : ℝ)/2)) * ENNReal.ofReal (r^(d-1)) *
        ENNReal.ofReal (Real.exp (-(r^2))) := by
  have hd0 : 0 < (d : ℝ)/2 := by positivity
  have hg : 0 < Real.Gamma ((d : ℝ)/2) := Real.Gamma_pos_of_pos hd0
  have hp : r * (r^2)^((d : ℝ)/2-1) = r^(d-1) := by
    rw [← Real.rpow_natCast_mul hr.le]
    calc
      _ = r^(1 : ℝ) * r^((2 : ℝ)*((d : ℝ)/2-1)) := by norm_num only [Real.rpow_one,Nat.cast_ofNat]
      _ = r^((d-1 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hr]
        congr 1
        rw [Nat.cast_sub hd]
        norm_num
        ring
      _ = _ := Real.rpow_natCast r (d-1)
  rw [gammaPDF_of_nonneg (sq_nonneg r)]
  simp only [Real.one_rpow,one_mul]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = (2/Real.Gamma ((d : ℝ)/2)) * (r*(r^2)^((d : ℝ)/2-1)) * Real.exp (-(r^2)) := by ring
    _ = _ := by rw [hp]

end SqrtDiffusion.Simulation
