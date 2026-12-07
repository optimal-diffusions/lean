import SqrtDiffusion.Algorithm.NovemberFORSPosteriorIncrementInterpolation
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLHeatChain

/-! Coefficients and laws in the physical variance convention of the
actual capped FORS program. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem heatDenoiser_physicalScale (π : Measure V) [IsFiniteMeasure π] (u : ℝ) (z : V) :
    heatDenoiser π u (Oracle.noiseScale u • z) = Oracle.noiseScale u • Channel.posteriorMean π u z := by
  rw [Oracle.physical_tweedie,smul_add,smul_smul,←pow_two,Oracle.noiseScale_sq]
  rfl

theorem heatDenoiser_physicalIncrement_sq (π : Measure V) [IsFiniteMeasure π]
    (u v : ℝ) (z g : V) :
    ‖heatDenoiser π u (Oracle.noiseScale u • z) -
      heatDenoiser π v (Oracle.noiseScale v • Channel.reheat u v z g)‖^2 =
    Oracle.noiseVariance v *
      ‖Real.exp (v-u) • Channel.posteriorMean π u z-
        Channel.posteriorMean π v (Channel.reheat u v z g)‖^2 := by
  have hr : Oracle.noiseScale v*Real.exp (v-u)=Oracle.noiseScale u := by
    unfold Oracle.noiseScale
    rw [←Real.exp_add]
    congr 1
    ring
  rw [heatDenoiser_physicalScale,heatDenoiser_physicalScale,← hr,←smul_smul,←smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Oracle.noiseScale_pos _),mul_pow,Oracle.noiseScale_sq]

theorem physicalIncrement_MGF_intrinsic (π : Measure V) [IsProbabilityMeasure π]
    {u v δ c : ℝ} (hδ : 0<δ) (hvu : v≤u) (hv : v≤ -Real.log δ/2)
    (hc : 0≤c) (hc₁ : c*Oracle.noiseVariance v≤1/32) :
    (∫⁻ w : V × V, ENNReal.ofReal (Real.exp (c *
      ‖heatDenoiser π u w.2-heatDenoiser π v w.1‖^2)) ∂heatBridgeJoint π v u) ≤
      ENNReal.ofReal (Real.exp (512*c*Oracle.noiseVariance v*
        Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support)) := by
  let q := fun w : V × V => ENNReal.ofReal (Real.exp (c *
    ‖heatDenoiser π u w.2-heatDenoiser π v w.1‖^2))
  let L := fun z : V => Oracle.noiseScale u • z
  let f := fun p : V × V =>
    (p.1 + Real.sqrt (Oracle.noiseVariance v-Oracle.noiseVariance u) • p.2,p.1)
  have hq : Measurable q := by
    have hn := Channel.measurable_posteriorMean π
    have hu := hn.comp (show Measurable (fun x : V => (u,(Oracle.noiseScale u)⁻¹ • x)) by fun_prop)
    have hv' := hn.comp (show Measurable (fun x : V => (v,(Oracle.noiseScale v)⁻¹ • x)) by fun_prop)
    dsimp only [q,heatDenoiser,Oracle.physicalScore]
    fun_prop
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hmap : ((Oracle.physicalOutputLaw π u).prod (stdGaussian V)) =
      ((Channel.outputLaw π u).prod (stdGaussian V)).map (Prod.map L id) := by
    change ((Channel.outputLaw π u).map L).prod (stdGaussian V) = _
    simpa only [Measure.map_id] using Measure.map_prod_map (Channel.outputLaw π u) (stdGaussian V) hL
      (measurable_id : Measurable (id : V→V))
  change (∫⁻ w,q w ∂heatBridgeJoint π v u) ≤ _
  rw [heatBridgeJoint,hmap,Measure.map_map hf (hL.prodMap measurable_id),
    lintegral_map hq (hf.comp (hL.prodMap measurable_id))]
  have he (w : V × V) : q ((f ∘ Prod.map L id) w) =
      ENNReal.ofReal (Real.exp ((c*Oracle.noiseVariance v)*
        ‖Real.exp (v-u) • Channel.posteriorMean π u w.1 -
          Channel.posteriorMean π v (Channel.reheat u v w.1 w.2)‖^2)) := by
    change ENNReal.ofReal (Real.exp (c*‖
      heatDenoiser π u (Oracle.noiseScale u • w.1) -
      heatDenoiser π v (Oracle.noiseScale u • w.1 +
        Real.sqrt (Oracle.noiseVariance v-Oracle.noiseVariance u) • w.2)‖^2)) = _
    rw [←physical_scaled_reheat u v hvu,heatDenoiser_physicalIncrement_sq,←mul_assoc]
  simp_rw [he]
  exact (Channel.posteriorIncrement_bridge_intrinsic_scaled π hδ hvu hv
    (mul_nonneg hc (Real.exp_pos _).le) hc₁).trans_eq (by
      congr 2
      unfold Oracle.noiseVariance
      ring)

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
