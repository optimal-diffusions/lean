import SqrtDiffusion.Parameters.RetainedCalibrationScales
import SqrtDiffusion.Parameters.ScheduleScaleBounds
import SqrtDiffusion.Parameters.ReservationScaleBounds

/-! # Schedule bridge: comparison of the exact schedule and the general schedule

Manuscript (`main_upper_v2_sections`, commit `4d72817`): the exact-score schedule `eq:exact-schedule`
(`predictor_corrector_algorithm.tex`, ~l.292: `η = h_c = 1/(𝔏₂²√𝔡₂)`, `h_f = h_c²`,
`L_h = 1/(𝔏₂⁴ max{h,h_f})`) and the general schedule `eq:schedule` (`appendix_algorithmic_details.tex`,
~l.560: `h_c = 1/((n₀+𝔏₁)𝔏₂⁷)`, `h_f = 1/(𝔏₂⁴𝔡₂)`, `η = (n₀+𝔏₁)/𝔡₂`,
`ε_h = 𝔏₂⁻²√(η/h̄)`).  `prop:exact-predictor-certificate` holds "for either parameter schedule".

Lean: `ExactSchedule c data` is a structure without fields (the exact schedule is determined by
`Common ⟨c, data⟩`), `ReferenceSchedule c data` carries the complexity parameter `n₀`.

## Comparison facts (for every `n₀` with `√d* ≤ n₀ ≤ d*`; `r` reference, `e` exact)

* `schedBridge_common_eq` : the common data (`J = K_Pic = J_cov`, `𝔏₁, 𝔏₂, 𝔡₁, 𝔡₂`, `C₀`) are literally
  the same, since both schedules sit on `Common ⟨c, data⟩`;
* `schedBridge_hF_eq`     : `h_f^{gen} = h_f^{ex}`, hence `h̄` and `L_h` agree as functions of `h`;
* `schedBridge_hC_le`     : `h_c^{gen} ≤ h_c^{ex}`;
* `schedBridge_eta_ge`    : `η^{ex} ≤ η^{gen}`;
* `schedBridge_epsilon_ge`: `ε_h^{ex} ≤ ε_h^{gen}` for every `h` (`ε_h = √(η L_h)` for both);
* `schedBridge_clipRadius_ge` : `R_h^{ex} ≤ R_h^{gen}`.

Not comparable and not needed: `h_f ≤ h_c` holds for the general schedule iff `(n₀+𝔏₁)𝔏₂² ≤ 𝔡₁`
(`schedBridge_hF_le_hC_iff`); otherwise the general schedule has no coarse interval.  The startup
`ReferenceSchedule.startup = h/2^J` agrees with the mesh's own `directCoarseStartup J h`, which the direct
construction uses for both schedules; it is a function of `Common.J` alone.

The abstraction layer `SchedBridgeData` records the only scalars that the exact certificates read:
`h_f, h_c, η` (the tolerance `L_h` and `ε_h = √(η L_h)` are then determined).  `Admissible` says:
same `h_f`, `h_c ≤ h_c^{ex}`, `η ≥ η^{ex}`.  Both schedules give admissible data.
-/
noncomputable section

namespace SqrtDiffusion.Parameters

/-- The unique exact schedule on the given constants and data (the structure has no fields). -/
def schedBridgeExact (c : Constants) (data : ProblemData) : ExactSchedule c data := ⟨⟩

/-- Every exact schedule on the same constants and data is the one above. -/
theorem schedBridge_exact_unique {c : Constants} {data : ProblemData} (e : ExactSchedule c data) :
    e = schedBridgeExact c data := rfl

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

/-- `√𝔡₂ ≤ (n₀+𝔏₁)𝔏₂`, from `𝔡₁ ≤ (n₀+𝔏₁)²` (i.e. `√d* ≤ n₀`) and `𝔏₂ ≥ 1`. -/
theorem schedBridge_sqrt_d2_le (r : ReferenceSchedule c data) :
    Real.sqrt r.common.d2 ≤ (r.n0 + r.common.L1) * r.common.L2 := by
  have hN := r.retainedCal_d1_le_sq
  have hL := r.common.one_lt_L2
  have hd1 := r.common.d1_pos
  apply Real.sqrt_le_iff.2
  refine ⟨by have := r.retainedCal_one_le_n0_add_L1; positivity, ?_⟩
  change r.common.L2 * r.common.d1 ≤ ((r.n0 + r.common.L1) * r.common.L2) ^ 2
  have h1 : r.common.L2 * r.common.d1 ≤ r.common.L2 * (r.n0 + r.common.L1) ^ 2 :=
    mul_le_mul_of_nonneg_left hN r.common.L2_pos.le
  have h2 : r.common.L2 * (r.n0 + r.common.L1) ^ 2 ≤ r.common.L2 ^ 2 * (r.n0 + r.common.L1) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

/-- The common data of the two schedules coincide (`J = K_Pic = J_cov`, `𝔏₁, 𝔏₂, 𝔡₁, 𝔡₂`, ...). -/
theorem schedBridge_common_eq (r : ReferenceSchedule c data) (e : ExactSchedule c data) :
    r.common = e.common := rfl

/-- `h_f^{gen} = h_f^{ex}`: both equal `1/(𝔏₂⁴𝔡₂)`. -/
theorem schedBridge_hF_eq (r : ReferenceSchedule c data) (e : ExactSchedule c data) :
    r.hF = e.hF := by
  rw [← one_div_one_div r.hF, ← one_div_one_div e.hF, e.reservation_inv_hF]
  unfold hF
  rw [one_div_one_div]
  rfl

theorem schedBridge_barH_eq (r : ReferenceSchedule c data) (e : ExactSchedule c data) (h : ℝ) :
    r.barH h = e.barH h := by
  unfold barH ExactSchedule.barH; rw [r.schedBridge_hF_eq e]

/-- The local tolerance `L_h` is the same function of `h` for both schedules. -/
theorem schedBridge_tolerance_eq (r : ReferenceSchedule c data) (e : ExactSchedule c data) (h : ℝ) :
    r.tolerance h = e.tolerance h := by
  unfold tolerance ExactSchedule.tolerance; rw [r.schedBridge_hF_eq e]; rfl

/-- `h_c^{gen} ≤ h_c^{ex}`: a root interval of the general schedule is a step of the exact schedule. -/
theorem schedBridge_hC_le (r : ReferenceSchedule c data) (e : ExactSchedule c data) :
    r.hC ≤ e.hC := by
  have hs := r.schedBridge_sqrt_d2_le
  have hL := r.common.one_lt_L2
  have hsd : 0 < Real.sqrt r.common.d2 := Real.sqrt_pos.2 r.common.d2_pos
  have hN := r.retainedCal_one_le_n0_add_L1
  unfold hC ExactSchedule.hC
  apply one_div_le_one_div_of_le (by positivity)
  have hL3 : r.common.L2 ^ 3 ≤ r.common.L2 ^ 7 := pow_le_pow_right₀ hL.le (by decide)
  have hL2 : r.common.L2 ^ 2 * Real.sqrt r.common.d2 ≤
      r.common.L2 ^ 2 * ((r.n0 + r.common.L1) * r.common.L2) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  calc r.common.L2 ^ 2 * Real.sqrt e.common.d2
      ≤ r.common.L2 ^ 2 * ((r.n0 + r.common.L1) * r.common.L2) := hL2
    _ = (r.n0 + r.common.L1) * r.common.L2 ^ 3 := by ring
    _ ≤ (r.n0 + r.common.L1) * r.common.L2 ^ 7 :=
        mul_le_mul_of_nonneg_left hL3 (by linarith)

/-- `η^{ex} ≤ η^{gen}`: `1/(𝔏₂²√𝔡₂) ≤ (n₀+𝔏₁)/𝔡₂`. -/
theorem schedBridge_eta_ge (r : ReferenceSchedule c data) (e : ExactSchedule c data) :
    e.eta ≤ r.eta := by
  have hs := r.schedBridge_sqrt_d2_le
  have hL := r.common.one_lt_L2
  have hsd : 0 < Real.sqrt r.common.d2 := Real.sqrt_pos.2 r.common.d2_pos
  have hd2 := r.common.d2_pos
  have hN := r.retainedCal_one_le_n0_add_L1
  have hsq : Real.sqrt r.common.d2 * Real.sqrt r.common.d2 = r.common.d2 := Real.mul_self_sqrt hd2.le
  unfold ExactSchedule.eta ExactSchedule.hC eta
  rw [div_le_div_iff₀ (by positivity) hd2]
  change 1 * r.common.d2 ≤ (r.n0 + r.common.L1) * (r.common.L2 ^ 2 * Real.sqrt r.common.d2)
  have h1 : r.common.d2 ≤ Real.sqrt r.common.d2 * ((r.n0 + r.common.L1) * r.common.L2) := by
    calc r.common.d2 = Real.sqrt r.common.d2 * Real.sqrt r.common.d2 := hsq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hsd.le
  have h2 : Real.sqrt r.common.d2 * ((r.n0 + r.common.L1) * r.common.L2) ≤
      Real.sqrt r.common.d2 * ((r.n0 + r.common.L1) * r.common.L2 ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hsd.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  calc 1 * r.common.d2 ≤ _ := by rw [one_mul]; exact h1
    _ ≤ _ := h2
    _ = _ := by ring

/-- For both schedules `ε_h = √(η L_h)`. -/
theorem schedBridge_epsilon_eq_sqrt (r : ReferenceSchedule c data) (h : ℝ) :
    r.epsilon h = Real.sqrt (r.eta * r.tolerance h) := by
  rw [← r.epsilon_sq h, Real.sqrt_sq (r.epsilon_pos h).le]

/-- `ε_h^{ex} ≤ ε_h^{gen}` for every step `h`. -/
theorem schedBridge_epsilon_ge (r : ReferenceSchedule c data) (e : ExactSchedule c data) (h : ℝ) :
    e.epsilon h ≤ r.epsilon h := by
  rw [r.schedBridge_epsilon_eq_sqrt h, r.schedBridge_tolerance_eq e h]
  unfold ExactSchedule.epsilon
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (r.schedBridge_eta_ge e) (e.tolerance_pos h).le)

/-- `R_h^{ex} = C_clip ε_h^{ex} ≤ C_clip[ε_h^{gen} + √(η h 𝔏₁) L_h] = R_h^{gen}`. -/
theorem schedBridge_clipRadius_ge (r : ReferenceSchedule c data) (e : ExactSchedule c data) (h : ℝ) :
    e.clipRadius h ≤ r.clipRadius h := by
  unfold ExactSchedule.clipRadius clipRadius
  apply mul_le_mul_of_nonneg_left _ r.common.constants.Cclip_pos.le
  have : 0 ≤ Real.sqrt (r.eta * h * r.common.L1) * r.tolerance h :=
    mul_nonneg (Real.sqrt_nonneg _) (r.tolerance_pos h).le
  linarith [r.schedBridge_epsilon_ge e h]

/-- The general schedule has coarse intervals exactly when `(n₀+𝔏₁)𝔏₂² ≤ 𝔡₁`
(`h_f ≤ h_c`); otherwise every interval is fine. -/
theorem schedBridge_hF_le_hC_iff (r : ReferenceSchedule c data) :
    r.hF ≤ r.hC ↔ (r.n0 + r.common.L1) * r.common.L2 ^ 2 ≤ r.common.d1 := by
  have hL := r.common.L2_pos
  have hN := r.retainedCal_one_le_n0_add_L1
  have h5 : 0 < r.common.L2 ^ 5 := pow_pos hL 5
  unfold hF hC
  rw [one_div_le_one_div (by have := r.common.d2_pos; positivity) (by positivity)]
  change (r.n0 + r.common.L1) * r.common.L2 ^ 7 ≤ r.common.L2 ^ 4 * (r.common.L2 * r.common.d1) ↔ _
  have e1 : (r.n0 + r.common.L1) * r.common.L2 ^ 7 = r.common.L2 ^ 5 * ((r.n0 + r.common.L1) * r.common.L2 ^ 2) := by ring
  have e2 : r.common.L2 ^ 4 * (r.common.L2 * r.common.d1) = r.common.L2 ^ 5 * r.common.d1 := by ring
  rw [e1, e2]
  exact mul_le_mul_iff_right₀ h5

/-- The fine scale of the general schedule is below the root length of the exact schedule. -/
theorem schedBridge_hF_lt_exact_hC (r : ReferenceSchedule c data) (e : ExactSchedule c data) :
    r.hF < e.hC := by
  rw [r.schedBridge_hF_eq e]; exact e.hF_lt_hC

/-- A coarse step of the general schedule lies in the coarse range of the exact schedule. -/
theorem schedBridge_window (r : ReferenceSchedule c data) (e : ExactSchedule c data) {h : ℝ}
    (hlo : r.hF ≤ h) (hhi : h ≤ r.hC) : e.hF ≤ h ∧ h ≤ e.hC :=
  ⟨(r.schedBridge_hF_eq e).symm.le.trans hlo, hhi.trans (r.schedBridge_hC_le e)⟩

/-- Calibration scale for the exact certificates, on the general window: `h² 𝔡₂ ≤ (h_c^{ex})² 𝔡₂ = 𝔏₂⁻⁴`
(the exact schedule's squaring relation), for every `h ≤ h_c^{gen}`; the sharper `𝔏₂⁻¹³` is
`retainedCal_h_sq_mul_d2_le`. -/
theorem schedBridge_step_sq_mul_d2_le (r : ReferenceSchedule c data) (e : ExactSchedule c data)
    {h : ℝ} (hh : 0 ≤ h) (hhi : h ≤ r.hC) : h ^ 2 * r.common.d2 ≤ 1 / r.common.L2 ^ 4 := by
  have hex : h ≤ e.hC := hhi.trans (r.schedBridge_hC_le e)
  have h1 : h ^ 2 ≤ e.hC ^ 2 := pow_le_pow_left₀ hh hex 2
  have h2 : e.hC ^ 2 * r.common.d2 = 1 / r.common.L2 ^ 4 := by
    rw [← e.hF_eq_hC_sq]
    have h3 : 1 = (r.common.L2 ^ 4 * r.common.d2) * e.hF :=
      (div_eq_iff e.hF_pos.ne').1 e.reservation_inv_hF
    rw [eq_div_iff (pow_pos r.common.L2_pos 4).ne']
    linarith
  calc h ^ 2 * r.common.d2 ≤ e.hC ^ 2 * r.common.d2 :=
        mul_le_mul_of_nonneg_right h1 r.common.d2_pos.le
    _ = _ := h2

/-- The fine scale of the general schedule is the square of the exact root length, `h_f = (h_c^{ex})²`. -/
theorem schedBridge_hF_eq_exact_hC_sq (r : ReferenceSchedule c data) (e : ExactSchedule c data) :
    r.hF = e.hC ^ 2 := by
  rw [r.schedBridge_hF_eq e]; exact e.hF_eq_hC_sq

/-- The scale relations of the general schedule that the constants-before-data calibrations use on the
root window `0 < h ≤ h_c^{gen}` (all instances of existing `retainedCal_*` and `initial_*` lemmas):
`(n₀+𝔏₁)h_c = 𝔏₂⁻⁷`, `η h_c 𝔡₂ = 𝔏₂⁻⁷`, `η h 𝔡₂ ≤ 𝔏₂⁻⁷`, `h² 𝔡₁ ≤ 𝔏₂⁻¹⁴`, `h² 𝔡₂ ≤ 𝔏₂⁻¹³`,
`h L_h ≤ 𝔏₂⁻⁴`, `L_h ≥ 1`, `ε_h ≥ 𝔏₂⁻²` and `ε_h² = η L_h`. -/
theorem schedBridge_reference_scales (r : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ r.hC) :
    (r.n0 + r.common.L1) * r.hC = 1 / r.common.L2 ^ 7 ∧
    r.eta * r.hC * r.common.d2 = 1 / r.common.L2 ^ 7 ∧
    r.eta * h * r.common.d2 ≤ 1 / r.common.L2 ^ 7 ∧
    h ^ 2 * r.common.d1 ≤ 1 / r.common.L2 ^ 14 ∧
    h ^ 2 * r.common.d2 ≤ 1 / r.common.L2 ^ 13 ∧
    h * r.tolerance h ≤ 1 / r.common.L2 ^ 4 ∧
    1 ≤ r.tolerance h ∧
    1 / r.common.L2 ^ 2 ≤ r.epsilon h ∧
    r.epsilon h ^ 2 = r.eta * r.tolerance h :=
  ⟨r.retainedCal_hC_mul, r.retainedCal_eta_mul_hC_mul_d2, r.retainedCal_eta_mul_h_mul_d2_le hhi,
    r.initial_step_sq_mul_d1_le_fourteen r.common.one_lt_L1.le hh.le hhi,
    r.retainedCal_h_sq_mul_d2_le hh.le hhi, r.step_mul_tolerance_le hh,
    r.retainedCal_one_le_tolerance hhi, r.retainedCal_inv_sq_le_epsilon hhi, r.epsilon_sq h⟩

end ReferenceSchedule

/-! ### The abstraction layer -/

/-- The scalars of a schedule that the exact-score predictor certificates read: the fine scale, the
root-interval length and the reverse-SDE strength.  `L_h` and `ε_h = √(η L_h)` are determined by them and by
`Common ⟨c, data⟩`; the counts and moment scales are those of `Common`. -/
structure SchedBridgeData (c : Constants) (data : ProblemData) where
  hC : ℝ
  hF : ℝ
  eta : ℝ

namespace SchedBridgeData
variable {c : Constants} {data : ProblemData}

def common (_D : SchedBridgeData c data) : Common := ⟨c, data⟩
def tolerance (D : SchedBridgeData c data) (h : ℝ) : ℝ := localTolerance D.common.L2 D.hF h
def epsilon (D : SchedBridgeData c data) (h : ℝ) : ℝ := Real.sqrt (D.eta * D.tolerance h)

/-- Admissibility with respect to the exact schedule `eq:exact-schedule`: the same fine scale, a root
length at most the exact one, and a strength at least the exact one. -/
def Admissible (D : SchedBridgeData c data) : Prop :=
  D.hF = (schedBridgeExact c data).hF ∧ D.hC ≤ (schedBridgeExact c data).hC ∧
    (schedBridgeExact c data).eta ≤ D.eta

theorem Admissible.hF_pos {D : SchedBridgeData c data} (hD : D.Admissible) : 0 < D.hF := by
  rw [hD.1]; exact (schedBridgeExact c data).hF_pos

theorem Admissible.eta_pos {D : SchedBridgeData c data} (hD : D.Admissible) : 0 < D.eta :=
  lt_of_lt_of_le (schedBridgeExact c data).eta_pos hD.2.2

theorem Admissible.tolerance_eq {D : SchedBridgeData c data} (hD : D.Admissible) (h : ℝ) :
    D.tolerance h = (schedBridgeExact c data).tolerance h := by
  unfold tolerance ExactSchedule.tolerance; rw [hD.1]; rfl

theorem Admissible.tolerance_pos {D : SchedBridgeData c data} (hD : D.Admissible) (h : ℝ) :
    0 < D.tolerance h := by
  rw [hD.tolerance_eq]; exact (schedBridgeExact c data).tolerance_pos h

/-- `ε_h^{ex} ≤ ε_h` for admissible data. -/
theorem Admissible.epsilon_ge {D : SchedBridgeData c data} (hD : D.Admissible) (h : ℝ) :
    (schedBridgeExact c data).epsilon h ≤ D.epsilon h := by
  unfold epsilon ExactSchedule.epsilon
  rw [hD.tolerance_eq]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hD.2.2
    ((schedBridgeExact c data).tolerance_pos h).le)

theorem Admissible.epsilon_pos {D : SchedBridgeData c data} (hD : D.Admissible) (h : ℝ) :
    0 < D.epsilon h :=
  lt_of_lt_of_le ((schedBridgeExact c data).epsilon_pos h) (hD.epsilon_ge h)

/-- A coarse or fine step of admissible data is a step of the exact schedule. -/
theorem Admissible.window {D : SchedBridgeData c data} (hD : D.Admissible) {h : ℝ}
    (hlo : D.hF ≤ h) (hhi : h ≤ D.hC) :
    (schedBridgeExact c data).hF ≤ h ∧ h ≤ (schedBridgeExact c data).hC :=
  ⟨hD.1 ▸ hlo, hhi.trans hD.2.1⟩

end SchedBridgeData

/-- The exact schedule is admissible data (with equality everywhere). -/
def ExactSchedule.schedBridgeData {c : Constants} {data : ProblemData} (e : ExactSchedule c data) :
    SchedBridgeData c data := ⟨e.hC, e.hF, e.eta⟩

theorem ExactSchedule.schedBridgeData_admissible {c : Constants} {data : ProblemData}
    (e : ExactSchedule c data) : e.schedBridgeData.Admissible :=
  ⟨rfl, le_rfl, le_rfl⟩

theorem ExactSchedule.schedBridgeData_epsilon {c : Constants} {data : ProblemData}
    (e : ExactSchedule c data) (h : ℝ) : e.schedBridgeData.epsilon h = e.epsilon h := rfl

/-- The general schedule `eq:schedule` as bridge data. -/
def ReferenceSchedule.schedBridgeData {c : Constants} {data : ProblemData}
    (r : ReferenceSchedule c data) : SchedBridgeData c data := ⟨r.hC, r.hF, r.eta⟩

theorem ReferenceSchedule.schedBridgeData_admissible {c : Constants} {data : ProblemData}
    (r : ReferenceSchedule c data) : r.schedBridgeData.Admissible :=
  ⟨r.schedBridge_hF_eq _, r.schedBridge_hC_le _, r.schedBridge_eta_ge _⟩

theorem ReferenceSchedule.schedBridgeData_tolerance {c : Constants} {data : ProblemData}
    (r : ReferenceSchedule c data) (h : ℝ) : r.schedBridgeData.tolerance h = r.tolerance h := rfl

theorem ReferenceSchedule.schedBridgeData_epsilon {c : Constants} {data : ProblemData}
    (r : ReferenceSchedule c data) (h : ℝ) : r.schedBridgeData.epsilon h = r.epsilon h :=
  (r.schedBridge_epsilon_eq_sqrt h).symm

end SqrtDiffusion.Parameters
