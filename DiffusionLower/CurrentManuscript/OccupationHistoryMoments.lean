import DiffusionLower.CurrentManuscript.OccupationWeightedMoments

/-! G45 with the literal posterior quantities and an arbitrary measurable history weight. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

theorem occupation_history_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    {s u δ D q : ℝ} (hs : 0<s) (hprec : s^2=1-(1/64:ℝ)) (hδ : 0<δ)
    (hu : u≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) (hq : 2≤q)
    (Z : Ω → E) (mZ : Measurable Z) (law : P.map Z=outputLaw μ u)
    (A : Ω → ℝ) (mA : Measurable A) (hA : ∀ω,0≤A ω) :
    let barD := 67108864*(D+q)
    let W := fun ω => exp (min (A ω) (3*q))
    let Y := fun ω => |occupationPotential μ (1/64) s u (Z ω)|+rebuiltTiltTheta μ s u (Z ω)+
      (operatorTrace (posteriorCovariance μ u (Z ω)))^2/barD
    Integrable (fun ω => W ω*Y ω) P ∧
      (∫ω,W ω*Y ω ∂P)≤exp 3*barD*(∫ω,W ω ∂P) := by
  intro barD W Y
  let B := fun ω => occupationMomentMark μ s u (Z ω)
  let H := fun ω => operatorTrace (posteriorCovariance μ u (Z ω))
  have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
  have hScale : 0<D+q := by linarith
  have hbar : 0<barD := by dsimp [barD]; positivity
  have mMark := measurable_occupation_moment_mark μ s u
  have mB : Measurable B := by
    change Measurable (occupationMomentMark μ s u ∘ Z)
    exact mMark.comp mZ
  have hB ω : 0≤B ω := occupation_moment_mark_nonneg μ s u (Z ω)
  have mH : Measurable H := by
    change Measurable ((fun p : ℝ × E => operatorTrace (posteriorCovariance μ p.1 p.2)) ∘ fun ω => (u,Z ω))
    exact (measurable_trace_posteriorCovariance μ).comp (measurable_const.prodMk mZ)
  have mY : Measurable Y := by
    have hEq : Y=(fun ω => B ω-H ω+(H ω)^2/barD) := by
      funext ω
      dsimp [Y,B,H,occupationMomentMark]
      ring
    rw [hEq]
    exact (mB.sub mH).add ((mH.pow_const 2).div_const barD)
  have hY ω : 0≤Y ω := by
    change 0≤|_|+rebuiltTiltTheta μ s u (Z ω)+_/barD
    exact add_nonneg (add_nonneg (abs_nonneg _) (integral_nonneg (fun x => posteriorTheta_nonneg μ u (Z ω) x)))
      (div_nonneg (sq_nonneg _) hbar.le)
  obtain ⟨he,hb⟩ := occupation_moment_mark_exponential μ hs hprec hδ hu hD
  have heMap : Integrable (fun z => exp (occupationMomentMark μ s u z/256)) (P.map Z) := law ▸ he
  have heB : Integrable (fun ω => exp (B ω/256)) P := heMap.comp_measurable mZ
  have hbB : (∫ω,exp (B ω/256) ∂P)≤exp (16*D) := by
    rw [←integral_map mZ.aemeasurable
      (((mMark.div_const 256).exp).aestronglyMeasurable),law]
    exact hb
  obtain ⟨iEnvelope,hEnvelope⟩ := occupation_weighted_exponential_mark P A B mA mB hA hB
    (by norm_num : (0:ℝ)<256) (by positivity : 0≤16*D) (by linarith : 1<q) hbar heB hbB
  change Integrable (fun ω => W ω*(B ω+B ω^2/barD)) P at iEnvelope
  have hDom ω : W ω*Y ω≤W ω*(B ω+B ω^2/barD) := by
    have hH0 : 0≤H ω := trace_posteriorCovariance_nonneg μ u (Z ω)
    have hHB : H ω≤B ω := by
      change _≤H ω+|_|+rebuiltTiltTheta μ s u (Z ω)
      have ht : 0≤rebuiltTiltTheta μ s u (Z ω) :=
        integral_nonneg (fun x => posteriorTheta_nonneg μ u (Z ω) x)
      linarith [abs_nonneg (occupationPotential μ (1/64) s u (Z ω))]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hSq := pow_le_pow_left₀ hH0 hHB 2
    have hDiv := div_le_div_of_nonneg_right hSq hbar.le
    change |occupationPotential μ (1/64) s u (Z ω)|+rebuiltTiltTheta μ s u (Z ω)+(H ω)^2/barD≤_
    change _≤(H ω+|occupationPotential μ (1/64) s u (Z ω)|+rebuiltTiltTheta μ s u (Z ω))+(B ω)^2/barD
    linarith
  have mW : Measurable W := (mA.min measurable_const).exp
  have iWY : Integrable (fun ω => W ω*Y ω) P := iEnvelope.mono' (mW.mul mY).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hY ω))).le.trans (hDom ω))
  refine ⟨iWY,((integral_mono iWY iEnvelope hDom).trans hEnvelope).trans ?_⟩
  have hLinear : 2*256*(16*D+q)≤8192*(D+q) := by nlinarith
  have hQuadratic : (2*256*(16*D+2*q))^2/barD≤D+q := by
    apply (div_le_iff₀ hbar).2
    have hh : 0≤2*256*(16*D+2*q) := by positivity
    have hSmall : 2*256*(16*D+2*q)≤8192*(D+q) := by nlinarith
    have hSq := pow_le_pow_left₀ hh hSmall 2
    dsimp [barD]
    nlinarith only [hSq]
  have hFinal : 2*256*(16*D+q)+(2*256*(16*D+2*q))^2/barD≤barD := by
    dsimp only [barD]
    nlinarith
  have hEW : 0≤∫ω,W ω ∂P := integral_nonneg (fun _ => (exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left hFinal (mul_nonneg (exp_pos 3).le hEW)
  exact hh.trans_eq (by ring)

end DiffusionLower.CurrentManuscript
