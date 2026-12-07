import SqrtDiffusion.Algorithm.V3ClaimAWireArith
import SqrtDiffusion.Parameters.DirApproxV3BndGuide
import SqrtDiffusion.Parameters.DirApproxV3KLSchedMargins
import SqrtDiffusion.Parameters.DirApproxSchedResidual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3Mom

/-!
# Claim A: the radius, precision and clipping conditions from the parameters

The numerical premises of the corrector theorem `claimA_two_radii` (`V3CorrectorTwoRadii`) for the coarse step
(`ε = ε_h`, `L = 7584 L_h`, clipping radius `R_h = C_clip[ε_h + √(η h 𝔏₁) L_h]`, anchor radius `√𝔡₂`, moment order `p = 3𝔏₁`)
and for the boundary step (`ε = 4E_b`, `L = 1 + D𝔡₁`, clipping radius `R_b = C_clip √(𝔡₂/2)`, strength `1/2`).

The extra lower bounds on `C_clip` and `C_{𝔏₁}` that these premises need are collected in `ClipHyp S`
(`clipMin ≤ C_clip`, `max (36 K_r) (2 C_clip) ≤ C_{𝔏₁}`, `K_r = retardedRadiusConst (1/32)`).
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.Execution.CorrectorV3

/-- The absolute constant of the anchor radius condition `hrad` (`κ = 1/32`). -/
def Kr : ℝ := retardedRadiusConst (1 / 32)

theorem Kr_nonneg : 0 ≤ Kr := by
  unfold Kr retardedRadiusConst
  exact le_max_of_le_right (by positivity)

/-- The absolute constant of the anchor radius condition of the boundary step (`κ = c_m/72 = 1/2304`). -/
def Kr2 : ℝ := retardedRadiusConst (1 / 2304)

theorem Kr2_nonneg : 0 ≤ Kr2 := by
  unfold Kr2 retardedRadiusConst
  exact le_max_of_le_right (by positivity)

theorem forwardMomentsExp_32 : forwardMomentsExp (1 / 32) = 1 / 1536 := by
  unfold forwardMomentsExp forwardMomentsStartExp
  norm_num

theorem forwardMomentsExp_2304 : forwardMomentsExp (1 / 2304) = 1 / 110592 := by
  unfold forwardMomentsExp forwardMomentsStartExp
  norm_num

/-- The absolute lower bound on `C_clip` (`κ = 1/32` for coarse steps, `κ = 1/2304` for boundary steps). -/
def clipMin : ℝ := 4 * 384 * (1 + 110592) * 15168

theorem one_le_clipMin : 1 ≤ clipMin := by unfold clipMin; norm_num

/-- Extra lower bounds on the absolute constants (`C_clip` and the base of `C_{𝔏₁}`). -/
structure ClipHyp (S : DirApproxSchedData) : Prop where
  hcm : S.X.cm = 1 / 32
  hCm : S.X.Cm = 16
  hClip : clipMin ≤ S.c.Cclip
  hCL1 : max (36 * Kr) (max (300 * Kr2) (2 * S.c.Cclip)) ≤ S.c.CL1

namespace ClipHyp
variable {S : DirApproxSchedData} (H : ClipHyp S)
include H

theorem Cclip_ge_one : 1 ≤ S.c.Cclip := one_le_clipMin.trans H.hClip

theorem Kr_le_L1 : 36 * Kr ≤ S.L1 :=
  ((le_max_left _ _).trans H.hCL1).trans S.CL1_le_L1

theorem Kr2_le_L1 : 300 * Kr2 ≤ S.L1 :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans H.hCL1).trans S.CL1_le_L1

theorem two_Cclip_le_L1 : 2 * S.c.Cclip ≤ S.L1 :=
  (((le_max_right _ _).trans (le_max_right _ _)).trans H.hCL1).trans S.CL1_le_L1

end ClipHyp

section Numerics
variable (S : DirApproxSchedData)

theorem eta_le_half : S.eta ≤ 1 / 2 := by
  have h1 := S.sched.retainedCal_eta_le_inv_L2
  have h2 := S.sixteen_le_L2
  have : 1 / S.L2 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact h1.trans this

theorem two_eta_h_le_log {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) : 2 * S.eta * h ≤ Real.log 2 := by
  have h1 := S.sched.retainedCal_eta_mul_h_mul_d2_le hhi
  have hd := S.sched.common.one_lt_d2.le
  have h2 : S.eta * h ≤ S.eta * h * S.d2 := by
    have := mul_nonneg (mul_nonneg S.sched.eta_pos.le hh.le) (sub_nonneg.2 hd)
    nlinarith
  have hL := S.sixteen_le_L2
  have h3 : 1 / S.L2 ^ 7 ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) ≤ S.L2 ^ 7 := by
      calc (16 : ℝ) ≤ S.L2 := hL
        _ = S.L2 ^ 1 := (pow_one _).symm
        _ ≤ S.L2 ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have := Real.log_two_gt_d9
  linarith

end Numerics


section Coarse
variable (S : DirApproxSchedData)

theorem coarse_tau {h : ℝ} (hhi : h ≤ S.hC) : h ≤ forwardMomentsTauStar (1 / 32) := by
  have hL := S.sched.common.retainedCal_hundred_le_L1 S.A S.retained
  have hb := S.L2_ge_big
  have := S.three_h_le_tauStar (κ := 1 / 32) hhi (by norm_num) (by nlinarith)
  have h0 := forwardMomentsTauStar_pos (κ := 1 / 32) (by norm_num)
  have hh0 : h ≤ 3 * h ∨ 3 * h < 0 := by
    by_cases hh : 0 ≤ h
    · left; linarith
    · right; linarith [not_le.1 hh]
  rcases hh0 with h1 | h1 <;> linarith

theorem coarse_h_le_one {h : ℝ} (hhi : h ≤ S.hC) : h ≤ 1 := hhi.trans S.hC_le_one

theorem sqrt_d2_sq : Real.sqrt S.d2 ^ 2 = S.d2 := Real.sq_sqrt S.d2_pos.le

theorem one_le_sqrt_d2 : 1 ≤ Real.sqrt S.d2 := by
  rw [Real.one_le_sqrt]; exact S.sched.common.one_lt_d2.le

variable {S}

theorem coarse_hrad (H : ClipHyp S) (h : ℝ) :
    Kr * (16 * S.d1 + S.eps h ^ 2) ≤ Real.sqrt S.d2 ^ 2 := by
  rw [sqrt_d2_sq]
  have h1 := S.sched.retainedCal_epsilon_sq_le_n0_add_L1 h
  have h2 := S.sched.retainedCal_n0_add_L1_le_d1
  have hd := S.d1_pos
  have hK := Kr_nonneg
  have hL := H.Kr_le_L1
  have hL12 := S.L1_le_L2
  have : Kr * (16 * S.d1 + S.eps h ^ 2) ≤ Kr * (17 * S.d1) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have h3 : Kr * (17 * S.d1) ≤ S.L1 * S.d1 := by nlinarith
  have h4 : S.L1 * S.d1 ≤ S.L2 * S.d1 := mul_le_mul_of_nonneg_right hL12 hd.le
  have : S.d2 = S.L2 * S.d1 := rfl
  linarith

theorem coarse_hprec {h : ℝ} (hhi : h ≤ S.hC) :
    S.eta * h * (3 * S.L1) * Real.sqrt S.d2 ^ 2 ≤ 1 / 16 := by
  rw [sqrt_d2_sq]
  have h1 := S.sched.retainedCal_eta_mul_h_mul_L1_mul_d2_le hhi
  have hL8 := S.L1_pow_eight_le_L2
  have hL1 := S.L1_ge
  have hL := S.L2_pos
  have e : S.eta * h * (3 * S.L1) * S.d2 = 3 * (S.eta * h * S.L1 * S.d2) := by ring
  rw [e]
  have h7 : 48 * S.L1 ≤ S.L2 ^ 7 := by
    have a : S.L1 ^ 8 = S.L1 * S.L1 ^ 7 := by ring
    have b : (48 : ℝ) ≤ S.L1 ^ 7 := by
      calc (48 : ℝ) ≤ 104 ^ 7 := by norm_num
        _ ≤ S.L1 ^ 7 := pow_le_pow_left₀ (by norm_num) hL1 7
    have c : S.L2 ≤ S.L2 ^ 7 := by
      calc S.L2 = S.L2 ^ 1 := (pow_one _).symm
        _ ≤ S.L2 ^ 7 := pow_le_pow_right₀ S.L2_ge_one (by norm_num)
    nlinarith
  have h8 : S.L1 / S.L2 ^ 7 ≤ 1 / 48 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

theorem coarse_rho (H : ClipHyp S) {h : ℝ} (hh : 0 < h) :
    S.sched.clipRadius h ^ 2 * h / S.eta ≤ 1 := by
  have h1 := S.sched.retainedCal_clipRadius_sq_mul_le hh
  have hL := S.L2_pos
  have hL1 := S.L1_le_L2
  have hC := H.two_Cclip_le_L1
  have hC1 := H.Cclip_ge_one
  have hL1p := S.L1_pos
  refine h1.trans ?_
  have hL4 : S.L1 / S.L2 ^ 8 ≤ 1 / S.L2 ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : S.L1 * S.L2 ^ 4 ≤ S.L2 * S.L2 ^ 4 := mul_le_mul_of_nonneg_right hL1 (by positivity)
    have h5 : S.L2 * S.L2 ^ 4 ≤ S.L2 ^ 8 := by
      calc S.L2 * S.L2 ^ 4 = S.L2 ^ 5 := by ring
        _ ≤ S.L2 ^ 8 := pow_le_pow_right₀ S.L2_ge_one (by norm_num)
    linarith
  have h4 : 4 * S.c.Cclip ^ 2 ≤ S.L2 ^ 4 := by
    have a : 2 * S.c.Cclip ≤ S.L2 := by linarith
    have b : (2 * S.c.Cclip) ^ 2 ≤ S.L2 ^ 2 := pow_le_pow_left₀ (by linarith) a 2
    have c : S.L2 ^ 2 ≤ S.L2 ^ 4 := pow_le_pow_right₀ (by linarith [S.L2_ge_one]) (by norm_num)
    nlinarith
  calc 2 * S.c.Cclip ^ 2 * (1 / S.L2 ^ 4 + S.L1 / S.L2 ^ 8)
      ≤ 2 * S.c.Cclip ^ 2 * (1 / S.L2 ^ 4 + 1 / S.L2 ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * S.c.Cclip ^ 2 / S.L2 ^ 4 := by ring
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h4

theorem coarse_hclip (H : ClipHyp S) (h : ℝ) :
    384 * (1 + 1 / forwardMomentsExp (1 / 32)) *
      (S.eps h + Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h)) ≤ S.sched.clipRadius h / 4 := by
  set A := S.eps h with hA
  set B := Real.sqrt (S.eta * h * S.L1) * S.tol h with hB
  have hA0 : 0 ≤ A := (S.sched.epsilon_pos h).le
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (S.sched.tolerance_pos h).le
  have hs3 : Real.sqrt (S.eta * h * (3 * S.L1)) ≤ 2 * Real.sqrt (S.eta * h * S.L1) := by
    have : S.eta * h * (3 * S.L1) = 3 * (S.eta * h * S.L1) := by ring
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  rw [forwardMomentsExp_32]
  have hK : 0 ≤ 384 * (1 + 1 / (1 / 1536 : ℝ)) := by positivity
  have h1 : S.eps h + Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h) ≤ 15168 * (A + B) := by
    have : Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h) ≤ 2 * Real.sqrt (S.eta * h * S.L1) * (7584 * S.tol h) :=
      mul_le_mul_of_nonneg_right hs3 (by have := S.sched.tolerance_pos h; positivity)
    have e : 2 * Real.sqrt (S.eta * h * S.L1) * (7584 * S.tol h) = 15168 * B := by rw [hB]; ring
    nlinarith
  have h2 : clipMin * (A + B) ≤ S.sched.clipRadius h := by
    have : S.sched.clipRadius h = S.c.Cclip * (A + B) := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right H.hClip (by linarith)
  calc _ ≤ 384 * (1 + 1 / (1 / 1536 : ℝ)) * (15168 * (A + B)) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ ≤ clipMin * (A + B) / 4 := by unfold clipMin; nlinarith [add_nonneg hA0 hB0]
    _ ≤ _ := by linarith

end Coarse

section Boundary
variable {S : DirApproxSchedData}

theorem bnd_tau {h : ℝ} (hf : h ≤ S.hF) : h ≤ forwardMomentsTauStar (1 / 32) := by
  have h1 := S.sched.retainedCal_hF_mul_d1
  have hd := S.sched.common.one_lt_d1.le
  have hL := S.L2_pos
  have hL16 := S.sixteen_le_L2
  have h2 : S.hF ≤ 1 / S.L2 ^ 5 := by
    have : S.hF * 1 ≤ S.hF * S.d1 := mul_le_mul_of_nonneg_left hd S.sched.hF_pos.le
    have h3 : S.hF * S.d1 = 1 / S.L2 ^ 5 := h1
    linarith
  have h3 : 1 / S.L2 ^ 5 ≤ 1 / 65 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (65 : ℝ) ≤ S.L2 ^ 5 := by
      calc (65 : ℝ) ≤ 16 ^ 5 := by norm_num
        _ ≤ S.L2 ^ 5 := pow_le_pow_left₀ (by norm_num) hL16 5
    linarith
  exact (hf.trans (h2.trans h3)).trans DirectApprox.one_div_sixtyFive_le_tauStar

theorem bnd_h_le_one {h : ℝ} (hf : h ≤ S.hF) : h ≤ 1 := by
  have h1 := S.sched.retainedCal_hF_mul_d1
  have hd := S.sched.common.one_lt_d1.le
  have : S.hF * 1 ≤ S.hF * S.d1 := mul_le_mul_of_nonneg_left hd S.sched.hF_pos.le
  have h3 : S.hF * S.d1 = 1 / S.L2 ^ 5 := h1
  have h4 : 1 / S.L2 ^ 5 ≤ 1 := by
    rw [div_le_one (by have := S.L2_pos; positivity)]
    exact one_le_pow₀ S.L2_ge_one
  linarith

theorem bnd_two_eta_h {h : ℝ} (hf : h ≤ S.hF) : 2 * (1 / 2) * h ≤ Real.log 2 := by
  have := bnd_tau hf
  have h2 := forwardMomentsTauStar_le_log_two (κ := 1 / 32) (by norm_num)
  linarith

theorem bnd_tau2 {h : ℝ} (hf : h ≤ S.hF) : h ≤ forwardMomentsTauStar (1 / 2304) := by
  have h1 := S.sched.retainedCal_hF_mul_d1
  have hd := S.sched.common.one_lt_d1.le
  have hL := S.L2_pos
  have hL16 := S.sixteen_le_L2
  have h2 : S.hF ≤ 1 / S.L2 ^ 5 := by
    have : S.hF * 1 ≤ S.hF * S.d1 := mul_le_mul_of_nonneg_left hd S.sched.hF_pos.le
    have h3 : S.hF * S.d1 = 1 / S.L2 ^ 5 := h1
    linarith
  have h3 : 1 / S.L2 ^ 5 ≤ 1 / 4609 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4609 : ℝ) ≤ S.L2 ^ 5 := by
      calc (4609 : ℝ) ≤ 16 ^ 5 := by norm_num
        _ ≤ S.L2 ^ 5 := pow_le_pow_left₀ (by norm_num) hL16 5
    linarith
  have h4 : (1 : ℝ) / 4609 ≤ forwardMomentsTauStar (1 / 2304) := by
    unfold forwardMomentsTauStar
    have hmin : min ((1 / 2304 : ℝ) / 2) 1 = 1 / 4608 := by norm_num
    rw [hmin]
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 4608)
    have e : (1 : ℝ) - (1 + 1 / 4608)⁻¹ = 1 / 4609 := by norm_num
    linarith
  linarith

theorem bnd_hrad (H : ClipHyp S) :
    Kr2 * ((18 + S.X.cm) * S.X.Cm * S.d1 + (4 * S.bndE) ^ 2) ≤ Real.sqrt S.d2 ^ 2 := by
  rw [sqrt_d2_sq]
  have hK := Kr2_nonneg
  have hL := H.Kr2_le_L1
  have hL12 := S.L1_le_L2
  have hd := S.d1_pos
  have hL16 := S.sixteen_le_L2
  have hE2 : (4 * S.bndE) ^ 2 ≤ S.d1 := by
    rw [mul_pow, S.bndE_sq]
    have : (4 : ℝ) ^ 2 * (S.d1 / (2 * S.L2)) = 8 * S.d1 / S.L2 := by field_simp; ring
    rw [this, div_le_iff₀ S.L2_pos]
    nlinarith
  have hK0 : (18 + S.X.cm) * S.X.Cm * S.d1 ≤ 290 * S.d1 := by
    rw [H.hcm, H.hCm]; nlinarith
  have h1 : Kr2 * ((18 + S.X.cm) * S.X.Cm * S.d1 + (4 * S.bndE) ^ 2) ≤ Kr2 * (300 * S.d1) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have h2 : Kr2 * (300 * S.d1) ≤ S.L1 * S.d1 := by nlinarith
  have h3 : S.L1 * S.d1 ≤ S.L2 * S.d1 := mul_le_mul_of_nonneg_right hL12 hd.le
  have : S.d2 = S.L2 * S.d1 := rfl
  linarith

theorem bnd_hprec {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    (1 / 2) * h * (3 * S.L1) * Real.sqrt S.d2 ^ 2 ≤ 1 / 16 := by
  rw [sqrt_d2_sq]
  have h1 := S.bnd_strength_le hh hf
  have hL16 := S.sixteen_le_L2
  have hL := S.L2_pos
  have e : (1 / 2) * h * (3 * S.L1) * S.d2 = 3 * ((1 / 2) * h * S.L1 * S.d2) := by ring
  rw [e]
  have : 1 / (2 * S.L2 ^ 3) ≤ 1 / 48 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) ^ 3 ≤ S.L2 ^ 3 := pow_le_pow_left₀ (by norm_num) hL16 3
    nlinarith
  linarith

theorem bnd_hclip (H : ClipHyp S) {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    384 * (1 + 1 / forwardMomentsExp (1 / 2304)) *
      (4 * S.bndE + Real.sqrt ((1 / 2) * h * (3 * S.L1)) * S.bndLcov) ≤ S.bndR / 4 := by
  have hn := S.bndNoise_le hh hf
  have hE := S.bndE_pos
  have hL2 := S.sixteen_le_L2
  have hs3 : Real.sqrt ((1 / 2) * h * (3 * S.L1)) ≤ 2 * Real.sqrt ((1 / 2) * h * S.L1) := by
    have : (1 / 2) * h * (3 * S.L1) = 3 * ((1 / 2) * h * S.L1) := by ring
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  rw [forwardMomentsExp_2304]
  have hK : 0 ≤ 384 * (1 + 1 / (1 / 110592 : ℝ)) := by positivity
  have h1 : 4 * S.bndE + Real.sqrt ((1 / 2) * h * (3 * S.L1)) * S.bndLcov ≤ 6 * S.bndE := by
    have : Real.sqrt ((1 / 2) * h * (3 * S.L1)) * S.bndLcov ≤ 2 * S.bndNoise h := by
      have hl := S.one_le_bndLcov
      calc Real.sqrt ((1 / 2) * h * (3 * S.L1)) * S.bndLcov
          ≤ (2 * Real.sqrt ((1 / 2) * h * S.L1)) * S.bndLcov :=
            mul_le_mul_of_nonneg_right hs3 (by linarith)
        _ = 2 * S.bndNoise h := by unfold DirApproxSchedData.bndNoise; ring
    linarith
  have h2 : S.bndR = S.c.Cclip * S.L2 * S.bndE := by
    unfold DirApproxSchedData.bndR DirApproxSchedData.bndE
    field_simp
  have hC := H.hClip
  have h3 : clipMin ≤ S.c.Cclip * S.L2 := by
    have := H.Cclip_ge_one
    nlinarith
  calc _ ≤ 384 * (1 + 1 / (1 / 110592 : ℝ)) * (6 * S.bndE) := mul_le_mul_of_nonneg_left h1 hK
    _ ≤ clipMin * S.bndE / 4 := by unfold clipMin; nlinarith
    _ ≤ S.bndR / 4 := by
      rw [h2]
      have := mul_le_mul_of_nonneg_right h3 hE.le
      linarith

theorem bnd_rho (H : ClipHyp S) {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    S.bndR ^ 2 * h / (1 / 2) ≤ 1 := by
  refine (S.bnd_clip_sq_le hh hf).trans ?_
  have hL := S.L2_pos
  have hC := H.two_Cclip_le_L1
  have hL1 := S.L1_le_L2
  have h4 : 4 * S.c.Cclip ^ 2 ≤ S.L2 ^ 4 := by
    have a : 2 * S.c.Cclip ≤ S.L2 := by linarith
    have b : (2 * S.c.Cclip) ^ 2 ≤ S.L2 ^ 2 := pow_le_pow_left₀ (by linarith [H.Cclip_ge_one]) a 2
    have c : S.L2 ^ 2 ≤ S.L2 ^ 4 := pow_le_pow_right₀ S.L2_ge_one (by norm_num)
    nlinarith
  rw [div_le_one (by positivity)]
  nlinarith

end Boundary

end SqrtDiffusion.Algorithm.V3ClaimAWire
