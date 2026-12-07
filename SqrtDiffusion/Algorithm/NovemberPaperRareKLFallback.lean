import SqrtDiffusion.Algorithm.NovemberPaperMainTheorem
import SqrtDiffusion.Algorithm.NovemberPaperVisitClockTail
import SqrtDiffusion.Probability.RareMixture

/-! Complete KL transfer from the verified main sampler to a rare mixture,
conditional on the external auxiliary sampler's endpoint KL bound. This
file does not supply that algorithm or its counted execution. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_physical_rare_KL_transfer (B : PaperUniversalPredata) {H A : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hacc : PaperUniformPhysicalAccuracy B H)
    {d : ℕ} (X : PaperPhysicalInput d) (prior : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure prior]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
      (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z -
        Oracle.physicalScore prior t z‖^2) ∂Oracle.physicalOutputLaw prior t) ≤
        ENNReal.ofReal (εsc^2))
    (θ : ℝ) (hθ0 : 0 < θ) (hθξ : θ ≤ X.ξ^2) (hθtail : Real.exp (-2*X.L) ≤ θ)
    (S : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure S]
    (hFin : klDiv (gaussianVarianceTarget prior X.δ) S ≠ ∞)
    (hFallback : (klDiv (gaussianVarianceTarget prior X.δ) S).toReal ≤ A*(X.ξ^2+X.L*εsc^2)) :
    klDiv (gaussianVarianceTarget prior X.δ) (probabilityMixture (X.algorithmOutput B score hs) S θ) ≤
      ENNReal.ofReal ((15*H+2+A)*X.L*(X.ξ^2+X.L^6/X.η*(εsc^2))) := by
  let T := X.ξ^2+X.L^6/X.η*(εsc^2)
  have hθh : θ ≤ 1/2 := hθξ.trans (by
    nlinarith only [X.xiPos, X.xiLt, mul_nonneg X.xiPos.le
      (sub_nonneg.mpr X.xiLt.le)])
  have hθ1 : θ < 1 := hθh.trans_lt (by norm_num)
  have hL : 1 ≤ X.L := (by norm_num : (1:ℝ) ≤ 2).trans (X.L_gt_two B).le
  have hη0 := X.etaPos
  have hη1 := X.etaLe
  have hL0 := zero_le_one.trans hL
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hAbsorb : X.L ≤ X.L^6/X.η := by
    apply (le_div_iff₀ hη0).2
    have h₁ : X.L * X.η ≤ X.L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hη1 hL0
    exact h₁.trans (by
      nth_rw 1 [← pow_one X.L]
      exact pow_le_pow_right₀ hL (by decide : 1 ≤ 6))
  have hfall' := hFallback.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hAbsorb (sq_nonneg εsc)) (X.ξ^2)) hA)
  have hlog := Real.log_le_log (Real.exp_pos _) hθtail
  rw [Real.log_exp] at hlog
  have hlogθ : Real.log (1/θ) ≤ 2*X.L := by
    rw [one_div, Real.log_inv]
    linarith only [hlog]
  have hden : 0 < 1-θ := sub_pos.mpr hθ1
  have hlog' := Real.log_le_sub_one_of_pos (one_div_pos.mpr hden)
  rw [one_div, Real.log_inv] at hlog'
  have hw : (1-θ)⁻¹ - 1 ≤ 2*θ := by
    have hEq : (1-θ)⁻¹ - 1 = θ/(1-θ) := by field_simp; ring
    rw [hEq, div_le_iff₀ hden]
    nlinarith only [mul_nonneg hθ0.le (sub_nonneg.mpr hθh)]
  have hneglog := hlog'.trans hw
  have hHT : 0 ≤ H*T := mul_nonneg hH hT
  have ha := hacc X prior hm hd score hs εsc hraw
  refine (klDiv_rareMixture_le (gaussianVarianceTarget prior X.δ)
    (X.algorithmOutput B score hs) S θ (H*T) (A*T) hθ0 hθ1 ha hFin hfall').trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hs1 : 7*(H*T) ≤ 7*(H*T)*X.L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 7*(H*T))
  have hs2 := mul_le_mul_of_nonneg_left hlogθ (show 0 ≤ 4*(H*T) by positivity)
  have hθT : θ ≤ T := hθξ.trans (le_add_of_nonneg_right (by positivity))
  have hTL : T ≤ X.L*T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hT
  have hs3 := mul_le_mul_of_nonneg_left (hθT.trans hTL) (show (0:ℝ)≤2 by norm_num)
  have hs4 := mul_le_mul_of_nonneg_left hTL hA
  change 7*(H*T)-Real.log (1-θ)+4*(H*T)*Real.log (1/θ)+A*T ≤ (15*H+2+A)*X.L*T
  linarith only [hs1,hs2,hs3,hs4,hneglog]

namespace PaperPhysicalInput

variable {d : ℕ} (X : PaperPhysicalInput d)

/-- A score-blind branch probability with a logarithmic KL price and enough
rarity to preserve the main algorithm's expected query complexity. -/
def fallbackWeight : ℝ := Real.exp (-2*X.L)

theorem fallbackWeight_pos : 0 < X.fallbackWeight := Real.exp_pos _

theorem fallbackWeight_le_accuracy : X.fallbackWeight ≤ X.ξ^2 :=
  (paper_visit_clock_tail_from_inputs X.hAmbient X.deltaPos X.deltaLe X.etaPos X.etaLe X.xiPos X.xiLt).2.2.2.2.1

theorem fallbackWeight_lt_one (B : PaperUniversalPredata) : X.fallbackWeight < 1 := by
  unfold fallbackWeight
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith only [X.L_gt_two B])

theorem fallbackWeight_mul_le_one (B : PaperUniversalPredata) {z : ℝ} (hz : z ≤ Real.exp X.L) :
    X.fallbackWeight*z ≤ 1 := by
  calc
    _ ≤ Real.exp (-2*X.L)*Real.exp X.L := mul_le_mul_of_nonneg_left hz X.fallbackWeight_pos.le
    _ = Real.exp (-X.L) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [X.L_gt_two B])

theorem fallbackWeight_instrumented_expected_query
    (B : PaperUniversalPredata) {Km Kf Qm Qf : ℝ} (hKm : 0 ≤ Km) (hKf : 0 ≤ Kf)
    (hQm : Qm ≤ Km*X.L^5*cappedQueryShape X.ds X.η X.L)
    (hQf : Qf ≤ Kf*(X.ds*X.L^2+X.L^3)) :
    (1-X.fallbackWeight)*Qm + X.fallbackWeight*Qf ≤
      (Km+2*Kf)*X.L^5*cappedQueryShape X.ds X.η X.L := by
  let θ := X.fallbackWeight
  let L := X.L
  let shape := cappedQueryShape X.ds X.η L
  have hL : 1 ≤ L := (by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hShape : 1 ≤ shape := one_le_cappedQueryShape
    (zero_le_one.trans X.intrinsicOne) X.etaPos.le hL
  have hθ0 : 0 ≤ θ := X.fallbackWeight_pos.le
  have hθ1 : θ ≤ 1 := (X.fallbackWeight_lt_one B).le
  have hdE : (d:ℝ) ≤ Real.exp L :=
    (paper_visit_clock_tail_from_inputs X.hAmbient X.deltaPos X.deltaLe X.etaPos X.etaLe X.xiPos X.xiLt).2.2.2.1
  have hd := X.fallbackWeight_mul_le_one B (X.intrinsicAmbient.trans hdE)
  have hlog := X.fallbackWeight_mul_le_one B (show L ≤ Real.exp L by
    linarith only [Real.add_one_le_exp L])
  have hfee : L^2 ≤ L^5*shape := by
    have h₁ : L^2 ≤ L^5 := pow_le_pow_right₀ hL (by decide)
    exact h₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hShape (pow_nonneg hL0 _))
  have hA : (1-θ)*Qm ≤ Km*L^5*shape := by
    have g : 0 ≤ Km*L^5*shape := by positivity
    exact (mul_le_mul_of_nonneg_left hQm (sub_nonneg.mpr hθ1)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) hθ0) g)
  have hR : θ*Qf ≤ 2*Kf*L^2 := by
    calc
      _ ≤ θ*(Kf*(X.ds*L^2+L^3)) := mul_le_mul_of_nonneg_left hQf hθ0
      _ = Kf*((θ*X.ds)*L^2+(θ*L)*L^2) := by ring
      _ ≤ Kf*(1*L^2+1*L^2) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hd (sq_nonneg L))
          (mul_le_mul_of_nonneg_right hlog (sq_nonneg L))) hKf
      _ = _ := by ring
  calc
    _ ≤ Km*L^5*shape+2*Kf*L^2 := add_le_add hA hR
    _ ≤ Km*L^5*shape+(2*Kf)*(L^5*shape) := add_le_add_right
      (mul_le_mul_of_nonneg_left hfee (show (0:ℝ) ≤ 2*Kf by positivity)) _
    _ = _ := by ring

/-- Even a deterministic subsidiary allowance with two further logarithms
can be absorbed by the score-blind rare coin. No uncapped-runtime moment is needed. -/
theorem fallbackWeight_deterministic_capped_query
    (B : PaperUniversalPredata) {Km Kf Qm Qf : ℝ} (hKm : 0 ≤ Km) (hKf : 0 ≤ Kf)
    (hQm : Qm ≤ Km*X.L^5*cappedQueryShape X.ds X.η X.L)
    (hQf : Qf ≤ Kf*(X.ds*X.L^4+X.L^5)) :
    (1-X.fallbackWeight)*Qm + X.fallbackWeight*Qf ≤
      (Km+2*Kf)*X.L^5*cappedQueryShape X.ds X.η X.L := by
  let θ := X.fallbackWeight
  let L := X.L
  let shape := cappedQueryShape X.ds X.η L
  have hL : 1 ≤ L := (by norm_num : (1:ℝ)≤2).trans (X.L_gt_two B).le
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hShape : 1 ≤ shape := one_le_cappedQueryShape
    (zero_le_one.trans X.intrinsicOne) X.etaPos.le hL
  have hθ0 : 0 ≤ θ := X.fallbackWeight_pos.le
  have hθ1 : θ ≤ 1 := (X.fallbackWeight_lt_one B).le
  have hdE : (d:ℝ) ≤ Real.exp L :=
    (paper_visit_clock_tail_from_inputs X.hAmbient X.deltaPos X.deltaLe X.etaPos X.etaLe X.xiPos X.xiLt).2.2.2.1
  have hd := X.fallbackWeight_mul_le_one B (X.intrinsicAmbient.trans hdE)
  have hlog := X.fallbackWeight_mul_le_one B (show L ≤ Real.exp L by
    linarith only [Real.add_one_le_exp L])
  have hfee : L^4 ≤ L^5*shape := by
    have h₁ : L^4 ≤ L^5 := pow_le_pow_right₀ hL (by decide)
    exact h₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hShape (pow_nonneg hL0 _))
  have hA : (1-θ)*Qm ≤ Km*L^5*shape := by
    have g : 0 ≤ Km*L^5*shape := by positivity
    exact (mul_le_mul_of_nonneg_left hQm (sub_nonneg.mpr hθ1)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) hθ0) g)
  have hR : θ*Qf ≤ 2*Kf*L^4 := by
    calc
      _ ≤ θ*(Kf*(X.ds*L^4+L^5)) := mul_le_mul_of_nonneg_left hQf hθ0
      _ = Kf*((θ*X.ds)*L^4+(θ*L)*L^4) := by ring
      _ ≤ Kf*(1*L^4+1*L^4) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hd (pow_nonneg hL0 4))
          (mul_le_mul_of_nonneg_right hlog (pow_nonneg hL0 4))) hKf
      _ = _ := by ring
  calc
    _ ≤ Km*L^5*shape+2*Kf*L^4 := add_le_add hA hR
    _ ≤ Km*L^5*shape+(2*Kf)*(L^5*shape) := add_le_add_right
      (mul_le_mul_of_nonneg_left hfee (show (0:ℝ) ≤ 2*Kf by positivity)) _
    _ = _ := by ring

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
