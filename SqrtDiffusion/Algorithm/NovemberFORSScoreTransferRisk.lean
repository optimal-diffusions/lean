import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferPointwise

/-! The two true score risks and their physical heat-clock factors in
CCDR v2, (40). Raw square integrability under the proposal is unnecessary. -/
noncomputable section
set_option maxHeartbeats 3700000
open MeasureTheory ProbabilityTheory InformationTheory SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def physicalFORSRawError (u : ℝ) (score₀ score₁ : ℝ → V → V) (x : V) : V :=
  score₁ (Oracle.noiseVariance u) x-score₀ (Oracle.noiseVariance u) x

theorem physicalFORSRawError_measurable (u : ℝ) (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁)) :
    Measurable (physicalFORSRawError u score₀ score₁) := by
  have h : Measurable (fun x : V => (Oracle.noiseVariance u,x)) := measurable_const.prodMk measurable_id
  exact (hs₁.comp h).sub (hs₀.comp h)

def physicalFORSRawRisk (u : ℝ) (score₀ score₁ : ℝ → V → V) (P : Measure V) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖physicalFORSRawError u score₀ score₁ x‖^2) ∂P

def physicalFORSPointwiseLaw (B uHot uCool : ℝ) (score : ℝ → V → V) (y : V) : Measure V :=
  physicalFORSClippedLaw B uCool (pairVariance uHot uCool) score
    (physicalFORSHotMean uHot uCool score y) (physicalFORSHotDenoiser uHot score y)

theorem physicalFORSPointwiseLaw_prob (B uHot uCool : ℝ) (hB : 0<B)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (y : V) :
    IsProbabilityMeasure (physicalFORSPointwiseLaw B uHot uCool score y) :=
  physicalFORSClippedLaw_prob _ _ _ hB score hs _ _

private theorem variance_formula (u v : ℝ) :
    pairVariance u v = (Oracle.noiseVariance u-Oracle.noiseVariance v)*Oracle.noiseVariance v /
      Oracle.noiseVariance u := by
  unfold pairVariance
  ring_nf

private theorem heat_variance_lt {u v : ℝ} (h : u < v) :
    Oracle.noiseVariance v < Oracle.noiseVariance u := by
  unfold Oracle.noiseVariance
  exact Real.exp_lt_exp.mpr (by linarith only [h])

private theorem hot_mean_cost (u v : ℝ) (huv : u<v) (score₀ score₁ : ℝ → V → V) (y : V) :
    ‖physicalFORSHotMean u v score₁ y-physicalFORSHotMean u v score₀ y‖^2/pairVariance u v =
      ((Oracle.noiseVariance u-Oracle.noiseVariance v)*Oracle.noiseVariance u/Oracle.noiseVariance v) *
        ‖physicalFORSRawError u score₀ score₁ y‖^2 := by
  let T := Oracle.noiseVariance u
  let t := Oracle.noiseVariance v
  let e := physicalFORSRawError u score₀ score₁ y
  have hT : 0<T := Real.exp_pos _
  have ht : 0<t := Real.exp_pos _
  have hΔ : 0<T-t := sub_pos.mpr (heat_variance_lt huv)
  have hg : physicalFORSHotMean u v score₁ y-physicalFORSHotMean u v score₀ y = (T-t) • e := by
    change y+(T-t) • score₁ T y-(y+(T-t) • score₀ T y) = (T-t) • (score₁ T y-score₀ T y)
    module
  rw [hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hΔ.le,variance_formula]
  change ((T-t)*‖e‖)^2/((T-t)*t/T) = ((T-t)*T/t)*‖e‖^2
  field_simp [hT.ne',ht.ne',hΔ.ne']

private theorem delta_field_formula (u v : ℝ) (score₀ score₁ : ℝ → V → V) (y x : V) :
    physicalFORSDeltaField v score₀ score₁ (physicalFORSHotDenoiser u score₀ y)
      (physicalFORSHotDenoiser u score₁ y) x =
      physicalFORSRawError v score₀ score₁ x -
        (Oracle.noiseVariance u/Oracle.noiseVariance v) • physicalFORSRawError u score₀ score₁ y := by
  let T := Oracle.noiseVariance u
  let t := Oracle.noiseVariance v
  change (score₁ t x-score₀ t x)-t⁻¹ • ((y+T • score₁ T y)-(y+T • score₀ T y)) =
    (score₁ t x-score₀ t x)-(T/t) • (score₁ T y-score₀ T y)
  rw [div_eq_mul_inv,mul_comm T t⁻¹]
  module

private theorem norm_sub_sq_le_two (x y : V) :
    ‖x-y‖^2≤2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x-y)) (norm_sub_le x y) 2
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]

/-- The clipped bounded cost is at most the two physical raw risks
with respective coefficients Δ and Δ times the ratio of hot/cold variances. -/
theorem physicalFORS_clipped_cost_le_two_raw_risks (B u v : ℝ) (huv : u<v)
    (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁))
    (P : Measure V) [IsProbabilityMeasure P] (y : V) :
    let t := Oracle.noiseVariance v
    let T := Oracle.noiseVariance u
    let Δ := T-t
    let τ := pairVariance u v
    let F := physicalFORSDeltaField v score₀ score₁
      (physicalFORSHotDenoiser u score₀ y) (physicalFORSHotDenoiser u score₁ y)
    ENNReal.ofReal (∫ x, physicalFORSClippedScoreCost B τ F x ∂P) ≤
      ENNReal.ofReal (2*(8*Real.pi^2/27)) *
        (ENNReal.ofReal ((Δ*T/t)*‖physicalFORSRawError u score₀ score₁ y‖^2) +
          ENNReal.ofReal Δ * physicalFORSRawRisk v score₀ score₁ P) := by
  intro t T Δ τ F
  let e := physicalFORSRawError v score₀ score₁
  let eu := physicalFORSRawError u score₀ score₁ y
  let k := 8*Real.pi^2/27
  let R := Δ*T/t
  let C := physicalFORSClippedScoreCost B τ F
  have hT : 0<T := Real.exp_pos _
  have ht : 0<t := Real.exp_pos _
  have hΔ : 0<Δ := sub_pos.mpr (heat_variance_lt huv)
  have htT : t≤T := le_of_lt (heat_variance_lt huv)
  have hτEq : τ = Δ*t/T := variance_formula u v
  have hτ : 0<τ := by rw [hτEq]; positivity
  have hτΔ : τ≤Δ := by
    rw [hτEq]
    exact (div_le_iff₀ hT).2 (mul_le_mul_of_nonneg_left htT hΔ.le)
  have hτR : τ*(T/t)^2=R := by
    rw [hτEq]
    dsimp only [R]
    field_simp
  have hk : 0≤k := by dsimp only [k]; positivity
  have hR : 0≤R := by dsimp only [R]; positivity
  have hE : Measurable e := physicalFORSRawError_measurable v score₀ score₁ hs₀ hs₁
  have hF : Measurable F := physicalFORSDeltaField_measurable v score₀ score₁ hs₀ hs₁ _ _
  have hC : Measurable C := physicalFORSClippedScoreCost_measurable B τ hF
  have hC0 : ∀ x,0≤C x := physicalFORSClippedScoreCost_nonneg B hτ.le F
  have hCu : ∀ x,C x≤(2*B)^2 := physicalFORSClippedScoreCost_le B τ F
  have hI := CCDR.fors_integrable_of_bound P hC (fun x => by rw [abs_of_nonneg (hC0 x)]; exact hCu x)
  have hpt (x : V) : C x ≤ (2*k)*(R*‖eu‖^2+Δ*‖e x‖^2) := by
    have heq : F x=e x-(T/t) • eu := delta_field_formula u v score₀ score₁ y x
    have hp := norm_sub_sq_le_two (e x) ((T/t) • eu)
    rw [←heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hT.le ht.le),mul_pow] at hp
    calc
      _ ≤ k*τ*‖F x‖^2 := min_le_left _ _
      _ ≤ k*τ*(2*(‖e x‖^2+(T/t)^2*‖eu‖^2)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2*k)*((τ*(T/t)^2)*‖eu‖^2+τ*‖e x‖^2) := by ring
      _ ≤ _ := by
        rw [hτR]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hτΔ (sq_nonneg _))) (by positivity)
  change ENNReal.ofReal (∫ x,C x ∂P) ≤ ENNReal.ofReal (2*k)*
    (ENNReal.ofReal (R*‖eu‖^2)+ENNReal.ofReal Δ*physicalFORSRawRisk v score₀ score₁ P)
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hC0)]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((2*k)*(R*‖eu‖^2+Δ*‖e x‖^2)) ∂P :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (show 0≤2*k by positivity), ENNReal.ofReal_add
        (mul_nonneg hR (sq_nonneg ‖eu‖)) (mul_nonneg hΔ.le (sq_nonneg _)),
        ENNReal.ofReal_mul hΔ.le]
      have hm : Measurable (fun x => ENNReal.ofReal (‖e x‖^2)) := (hE.norm.pow_const 2).ennreal_ofReal
      have hme : Measurable (fun x : V => ENNReal.ofReal (R * ‖eu‖^2) +
          ENNReal.ofReal Δ * ENNReal.ofReal (‖e x‖^2)) :=
        measurable_const.add (measurable_const.mul hm)
      rw [lintegral_const_mul _ hme,
        lintegral_add_left (show Measurable (fun _ : V => ENNReal.ofReal (R*‖eu‖^2)) from measurable_const),
        lintegral_const_mul _ hm,lintegral_const,measure_univ,mul_one]
      rfl

def physicalFORSKLRiskConstant (B : ℝ) : ℝ :=
  physicalFORSKLCostConstant B * (2*(8*Real.pi^2/27))

set_option maxHeartbeats 4900000 in
/-- Proposition F.2 conditionally on one true hot state. The reference
clipped law uses the exact field, while the perturbed law uses the literal
queried field. The two physical score costs are respectively Δ·T/t and Δ. -/
theorem physicalFORSPointwiseLaw_kl_transfer (B u v : ℝ) (hB : 0<B) (huv : u<v)
    (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁))
    (P : Measure V) [IsProbabilityMeasure P] (y : V) :
    let Δ := Oracle.noiseVariance u-Oracle.noiseVariance v
    let hot := ENNReal.ofReal ((Δ*Oracle.noiseVariance u/Oracle.noiseVariance v) *
      ‖physicalFORSRawError u score₀ score₁ y‖^2)
    let cold := ENNReal.ofReal Δ * physicalFORSRawRisk v score₀ score₁ P
    klDiv P (physicalFORSPointwiseLaw B u v score₁ y) ≤
      ENNReal.ofReal (physicalFORSKLBaseConstant B)*klDiv P (physicalFORSPointwiseLaw B u v score₀ y) +
      ENNReal.ofReal (physicalFORSKLMeanConstant B+physicalFORSKLRiskConstant B)*hot +
      ENNReal.ofReal (physicalFORSKLRiskConstant B)*cold := by
  intro Δ hot cold
  let R₀ := physicalFORSPointwiseLaw B u v score₀ y
  let R₁ := physicalFORSPointwiseLaw B u v score₁ y
  let τ := pairVariance u v
  let g₀ := physicalFORSHotMean u v score₀ y
  let g₁ := physicalFORSHotMean u v score₁ y
  let D₀ := physicalFORSHotDenoiser u score₀ y
  let D₁ := physicalFORSHotDenoiser u score₁ y
  let C := physicalFORSClippedScoreCost B τ (physicalFORSDeltaField v score₀ score₁ D₀ D₁)
  let A := physicalFORSKLBaseConstant B
  let M := physicalFORSKLMeanConstant B
  let D := physicalFORSKLCostConstant B
  let c := 2*(8*Real.pi^2/27)
  let S := ‖g₁-g₀‖^2/τ
  let U := ∫ x,C x ∂P
  have hT : 0<Oracle.noiseVariance u := Real.exp_pos _
  have ht : 0<Oracle.noiseVariance v := Real.exp_pos _
  have hΔ : 0<Δ := sub_pos.mpr (heat_variance_lt huv)
  have hτ : 0<τ := by rw [show τ=pairVariance u v from rfl,variance_formula]; exact div_pos (mul_pos hΔ ht) hT
  have hAp : 0<A := by dsimp only [A,physicalFORSKLBaseConstant]; positivity
  have hM : 0≤M := by dsimp only [M,physicalFORSKLMeanConstant]; positivity
  have hD : 0≤D := by dsimp only [D,physicalFORSKLCostConstant]; positivity
  have hc : 0≤c := by dsimp only [c]; positivity
  have hS : 0≤S := div_nonneg (sq_nonneg _) hτ.le
  have hU : 0≤U := integral_nonneg (physicalFORSClippedScoreCost_nonneg B hτ.le _)
  change klDiv P R₁ ≤ ENNReal.ofReal A*klDiv P R₀+ENNReal.ofReal (M+D*c)*hot+ENNReal.ofReal (D*c)*cold
  by_cases hfin : klDiv P R₀ = ∞
  · rw [hfin,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hAp), top_add,top_add]
    exact le_top
  obtain ⟨hR₁fin,h⟩ := physicalFORSClippedLaw_kl_transfer_finite B v hB hτ P score₀ score₁ hs₀ hs₁
    g₀ g₁ D₀ D₁ hfin
  change klDiv P R₁ ≠ ∞ at hR₁fin
  have hh : (klDiv P R₁).toReal ≤ A*(klDiv P R₀).toReal+M*S+D*U := h
  have hsH : ENNReal.ofReal S = hot := by
    change ENNReal.ofReal (‖g₁-g₀‖^2/pairVariance u v) = _
    rw [hot_mean_cost u v huv]
  have hmain : klDiv P R₁ ≤ ENNReal.ofReal A*klDiv P R₀+ENNReal.ofReal M*hot+ENNReal.ofReal D*ENNReal.ofReal U := by
    rw [←ENNReal.ofReal_toReal hR₁fin,←ENNReal.ofReal_toReal hfin,←hsH,
      ←ENNReal.ofReal_mul hAp.le,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul hD,
      ←ENNReal.ofReal_add (mul_nonneg hAp.le ENNReal.toReal_nonneg) (mul_nonneg hM hS),
      ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hAp.le ENNReal.toReal_nonneg) (mul_nonneg hM hS))
        (mul_nonneg hD hU)]
    exact ENNReal.ofReal_le_ofReal hh
  have hUC : ENNReal.ofReal U≤ ENNReal.ofReal c*(hot+cold) :=
    physicalFORS_clipped_cost_le_two_raw_risks B u v huv score₀ score₁ hs₀ hs₁ P y
  apply hmain.trans
  calc
    _ ≤ ENNReal.ofReal A*klDiv P R₀+ENNReal.ofReal M*hot+
        ENNReal.ofReal D*(ENNReal.ofReal c*(hot+cold)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hUC bot_le)
    _ = _ := by
      rw [ENNReal.ofReal_add hM (mul_nonneg hD hc), ENNReal.ofReal_mul hD]
      ring

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
