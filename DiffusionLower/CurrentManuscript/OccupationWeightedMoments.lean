import DiffusionLower.CurrentManuscript.OccupationHolder
import DiffusionLower.CurrentManuscript.OccupationMomentBounds

/-! The Hölder calculation for the actual absolute posterior mark and its square. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
set_option maxHeartbeats 650000

theorem occupation_weighted_exponential_mark {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Ω → ℝ)
    (mA : Measurable A) (mB : Measurable B) (hA : ∀ω,0≤A ω) (hB : ∀ω,0≤B ω)
    {C K q D : ℝ} (hC : 0<C) (hK : 0≤K) (hq : 1<q) (hD : 0<D)
    (he : Integrable (fun ω => exp (B ω/C)) P)
    (hb : (∫ω,exp (B ω/C) ∂P)≤exp K) :
    let W := fun ω => exp (min (A ω) (3*q))
    Integrable (fun ω => W ω*(B ω+B ω^2/D)) P ∧
      (∫ω,W ω*(B ω+B ω^2/D) ∂P)≤exp 3*(∫ω,W ω ∂P)*
        (2*C*(K+q)+(2*C*(K+2*q))^2/D) := by
  intro W
  have hq1 : 1≤q := hq.le
  have h2q1 : 1≤2*q := by linarith
  have mBq := SqrtDiffusion.Channel.memLp_of_exponential P B mB hB hC hK hq1 he hb
  have mB2q := SqrtDiffusion.Channel.memLp_of_exponential P B mB hB hC hK h2q1 he hb
  have mSq : MemLp (fun ω => B ω^2) (ENNReal.ofReal q) P := by
    have hh := mB2q.norm_rpow_div 2
    have hp : ENNReal.ofReal (2*q)/2=ENNReal.ofReal q := by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      congr 1
      ring
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,hp] using hh
  have hR1 := SqrtDiffusion.Channel.rpow_moment_root_le_of_exponential P B mB hB hC hK hq1 he hb
  have hR2 := SqrtDiffusion.Channel.rpow_moment_root_le_of_exponential P B mB hB hC hK h2q1 he hb
  have hPower ω : (B ω^2)^q=B ω^(2*q) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (hB ω)]
    norm_num
  have hRoot : (∫ω,(B ω^2)^q ∂P)^(1/q)≤(2*C*(K+2*q))^2 := by
    simp_rw [hPower]
    have hh := pow_le_pow_left₀ (rpow_nonneg
      (integral_nonneg (fun ω => rpow_nonneg (hB ω) (2*q))) _) hR2 2
    rw [←Real.rpow_natCast,←Real.rpow_mul
      (integral_nonneg (fun ω => rpow_nonneg (hB ω) (2*q)))] at hh
    norm_num only [Nat.cast_ofNat] at hh
    rw [show (2*q)⁻¹*(2:ℝ)=1/q by field_simp [(show q≠0 by linarith : q≠0)]] at hh
    exact hh
  obtain ⟨i1,b1⟩ := occupation_clipped_holder P hq A B mA hA hB mBq
  obtain ⟨i2,b2⟩ := occupation_clipped_holder P hq A (fun ω => B ω^2) mA hA
    (fun ω => sq_nonneg _) mSq
  change Integrable (fun ω => W ω*B ω) P at i1
  change Integrable (fun ω => W ω*B ω^2) P at i2
  have hEq : (fun ω => W ω*(B ω+B ω^2/D))=
      (fun ω => W ω*B ω+(W ω*B ω^2)/D) := by funext ω; ring
  rw [hEq]
  refine ⟨i1.add (i2.div_const D),?_⟩
  rw [integral_add i1 (i2.div_const D),integral_div]
  have w0 : 0≤exp 3*(∫ω,W ω ∂P) := mul_nonneg (exp_pos _).le
    (integral_nonneg (fun _ => (exp_pos _).le))
  have b1' := b1.trans (mul_le_mul_of_nonneg_left
    (show (∫ω,B ω^q ∂P)^(1/q)≤2*C*(K+q) by simpa only [one_div] using hR1) w0)
  have b2' := b2.trans (mul_le_mul_of_nonneg_left hRoot w0)
  have hSum := add_le_add b1' (div_le_div_of_nonneg_right b2' hD.le)
  exact hSum.trans_eq (by ring)

end DiffusionLower.CurrentManuscript
