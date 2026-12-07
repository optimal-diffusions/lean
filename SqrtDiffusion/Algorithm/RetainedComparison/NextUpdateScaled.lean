import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateNodal

/-!
# `eq:scaled-coefficient-bounds` at `ρ_J` for the next update (Track E2, part 3)

Source: `lem:scaled-coefficient-bounds` (snapshot 3632) and `eq:scaled-coefficient-bounds`, for the
retained exact-score iterates at the narrow ellipse parameter `ρ_J = 1 + c_ρ/J`
(`Predictor.rhoJ`), real nodes only (no ellipse covariance).

For the scaled Chebyshev coefficient `β_g = 𝒱_{ι,r}^{(ρ_J)} ζ^{[k+1]}` of the next update (retained
exact-score nodal data `ζ^{[k+1]}_p = m_{u_p}(Z^{[k+1]}_{u_p}) − e^{u_p−s} m_s`, `retainedCmpAuxCoefficient`),
under `RetainedCmpCertified … k` and the scale structure:

* `retainedCmp_auxCoefficient_norm_le`: `|β_g| ≤ Coeff`;
* `retainedCmp_auxCoefficientDeriv_frob_le`: `|D_zβ_g|_F ≤ 2 C_* e^{c_ρ} J Λ (10/3) L_hull`;
* `retainedCmp_auxCoefficient_signedTrace_le`: `|r_s·β_g − tr D_zβ_g| ≤ 2 C_* e^{c_ρ} J Λ · Trace`;
* `retainedCmp_auxCoefficient_loewner`: `⟨v,β_g⟩² ≤ Loewner ⟨C_s v, v⟩`, `Loewner ≤ 1`.

`retainedCmp_scaledCoefficient_bounds` packages them.  The directional Loewner bound is derived from the
direction-wise mean-offset bound of Track C summed with the weights of `𝒱`
(`retainedCmp_scaledWeight_sum_le`, total mass `≤ 8 C_* e^{c_ρ} J`).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

section Weights

variable {N M : ℕ} {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ}
variable (hm : RetainedMeshHyp s h x)
include hm

/-- **The weights of the scaled Chebyshev coefficient have total mass at most `8 C_* e^{c_ρ} J` at
`ρ_J`** (the dual form of `‖𝒱 f‖ ≤ 8 C_* e^{c_ρ} J ‖f‖_nodes`, applied to the real signs of the
weights). -/
theorem retainedCmp_scaledWeight_sum_le (Cs cρ : ℝ) (hC : 0 ≤ Cs) (hc : 0 ≤ cρ) (i : Fin M)
    (r : Fin (N + 1)) :
    ∑ p : Fin M × Fin (N + 1), |retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r p| ≤
      8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) := by
  classical
  let w : Fin M × Fin (N + 1) → ℝ := retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r
  let f : Fin M × Fin (N + 1) → ℝ := fun p => if 0 ≤ w p then 1 else -1
  have hf : ‖f‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p => ?_
    by_cases h0 : 0 ≤ w p <;> simp [f, h0]
  have hb := norm_retainedCmpScaledForm_rhoJ_le (hN := hN) hm Cs cρ i r hC hc f
  have hsum : retainedCmpScaledForm hN s x Cs (rhoJ cρ (N + 1)) i r f =
      ∑ p, |w p| := by
    simp only [retainedCmpScaledForm, LinearMap.coe_mk, AddHom.coe_mk, retainedCmpLinForm,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h0 : 0 ≤ w p
    · simp [f, h0, abs_of_nonneg h0, w]
    · simp [f, h0, abs_of_neg (not_le.mp h0), w]
  rw [hsum, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun p _ => abs_nonneg _)] at hb
  have hK : 0 ≤ 8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) := by positivity
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hf hK])

end Weights


section Scaled

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure prior] in
/-- `8 C_* e^{c_ρ} J ≤ 2 C_* e^{c_ρ} J Λ` (`Λ ≥ 4`). -/
theorem retainedCmp_eight_le_two_lam (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ) :
    8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ≤
      2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) := by
  have hLam := hS.Lam_bounds.1
  have hS0 : 0 ≤ 2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) := by
    have := hS.S_ge
    have := hS.J_pos
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hLam hS0]

variable (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
  (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z : EuclideanSpace ℝ ι} {k : ℕ}
  (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ)

include hm hS hc1 hcert

/-- **`eq:scaled-coefficient-bounds`, first bound.**  For the next update `k + 1`, every scaled
Chebyshev coefficient at `ρ_J` satisfies `|β_g| ≤ Coeff = 2 C_* e^{c_ρ} J Λ Node`
(`Node = 16 √(C(2) Q ℓ L_h)`, i.e. `|β_g| ≲_log √(L_h/𝔏₂)`). -/
theorem retainedCmp_auxCoefficient_norm_le (i : Fin M) (r : Fin (N + 1)) :
    ‖retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z‖ ≤
      retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ := by
  have hC := hS.aux_scale
  have h1 := norm_retainedCmpAuxCoefficient_rhoJ_le prior hN s x hm Cs cρ (k + 1) i r z
    (by linarith) hS.rho_nonneg
    (B := retainedTrajScaleNode (N + 1) b ℓ L) (fun k' _ j =>
      retainedCmp_nodeField_norm_le prior hm hS hc1 hcert le_rfl k' j)
  refine h1.trans ?_
  unfold retainedTrajScaleCoeff
  exact mul_le_mul_of_nonneg_right (retainedCmp_eight_le_two_lam hS)
    RetainedTrajectoryScale.node_nonneg

/-- **`eq:scaled-coefficient-bounds`, second bound.**  `|D_zβ_g|_F ≤ 2 C_* e^{c_ρ} J Λ ·
(10/3) L_hull`, `L_hull = 632 ℓ L_h` (i.e. `|D_zβ_g|_F ≲_log L_h`). -/
theorem retainedCmp_auxCoefficientDeriv_frob_le (i : Fin M) (r : Fin (N + 1)) :
    Real.sqrt (clmFrobeniusSq (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
      (k + 1) i r z)) ≤
      2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
        ((10 / 3) * retainedTrajScaleHullCov ℓ L) := by
  have hC := hS.aux_scale
  have h1 := sqrt_clmFrobeniusSq_retainedCmpAuxCoefficientDeriv_rhoJ_le prior hN s x hm Cs cρ
    (k + 1) i r z (by linarith) hS.rho_nonneg
    (B := (10 / 3) * retainedTrajScaleHullCov ℓ L) (fun k' _ j =>
      retainedCmp_fieldDeriv_frob_le prior hm hS hc1 hcert le_rfl k' j)
  refine h1.trans ?_
  have hH : 0 ≤ (10 / 3) * retainedTrajScaleHullCov ℓ L := by
    have := hS.hullCov_nonneg; positivity
  exact mul_le_mul_of_nonneg_right (retainedCmp_eight_le_two_lam hS) hH

/-- **`eq:scaled-coefficient-bounds`, third bound** (`eq:trace-bound` at the nodes):
`|r_s·β_g − tr D_zβ_g| ≤ 2 C_* e^{c_ρ} J Λ · Trace`, with the explicit `Trace` of
`retainedTrajScaleTrace` (i.e. `≲_log (h 𝔏₂)^{-1}`). -/
theorem retainedCmp_auxCoefficient_signedTrace_le (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) (i : Fin M) (r : Fin (N + 1)) :
    |⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ -
        Channel.operatorTrace (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
          (k + 1) i r z)| ≤
      2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
        retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ := by
  have hC := hS.aux_scale
  have h1 := abs_retainedCmp_signedTrace_auxCoefficient_rhoJ_le prior hN s x hm hp Cs cρ (k + 1)
    i r z (by linarith) hS.rho_nonneg
    (B := retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ) (fun k' _ j =>
      retainedCmp_traceData_le prior hm hS hc1 hcert hℓ le_rfl k' j)
  refine h1.trans ?_
  have hT0 : 0 ≤ retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ :=
    (abs_nonneg _).trans (retainedCmp_traceData_le prior hm hS hc1 hcert hℓ (r := k + 1) le_rfl
      ⟨0, hm.pos⟩ 0)
  exact mul_le_mul_of_nonneg_right (retainedCmp_eight_le_two_lam hS) hT0

/-- **`eq:scaled-coefficient-bounds`, fourth bound (direction-wise Loewner bound).**  For every
direction `v`, `⟨v, β_g⟩² ≤ Loewner · ⟨C_s v, v⟩`, with `Loewner = 2048 C(2) (C_* e^{c_ρ})² J³ Λ² ℓ/𝔏₂ ≤ 1`
(i.e. `β_gβ_gᵀ ⪯ (𝔏₁^C/𝔏₂) C_s`).  It follows from the direction-wise mean-offset bound of the hull
control at every node, summed with the weights of `𝒱` (total mass `≤ 8 C_* e^{c_ρ} J`) and the
Cauchy–Schwarz bound `⟨v,ζ_p⟩² ≤ v_p² M' ⟨C_s v, v⟩`. -/
theorem retainedCmp_auxCoefficient_loewner (i : Fin M) (r : Fin (N + 1))
    (v : EuclideanSpace ℝ ι) :
    ⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ ^ 2 ≤
      retainedTrajScaleLoewner (N + 1) b ℓ Cs cρ *
        ⟪Channel.posteriorCovariance prior s z v, v⟫ := by
  have hC := hS.aux_scale
  set V := ⟪Channel.posteriorCovariance prior s z v, v⟫ with hV
  have hV0 : 0 ≤ V := Channel.posteriorCovariance_nonneg prior s z v
  set Mq := 64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ with hMq
  have hC20 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hMq0 : 0 ≤ Mq := by have := hS.Q_nonneg; positivity
  set W := Real.sqrt (4 * (Mq * V)) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = 4 * (Mq * V) := Real.sq_sqrt (by positivity)
  -- the directional bound at every node
  have hnode : ∀ p : Fin M × Fin (N + 1),
      |⟪v, retainedCmpNodalField prior hN s x (k + 1) z p.1 p.2⟫| ≤ W := by
    intro p
    have hrow := retainedCmp_row prior hm hS hc1 hcert (le_refl (k + 1)) p.1 p.2
    have hmean := hrow.mean v
    have hmem : retainedNode hN x p.1 p.2 ∈ Icc s (s + h) := retainedPicardNode_mem hN hm p
    have hexp2 : Real.exp (retainedNode hN x p.1 p.2 - s) ^ 2 ≤ 4 := by
      have h1 : Real.exp (retainedNode hN x p.1 p.2 - s) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith [hmem.2])).trans hS.exp_h_le_two
      have h2 := Real.exp_pos (retainedNode hN x p.1 p.2 - s)
      nlinarith
    have hsq : ⟪v, retainedCmpNodalField prior hN s x (k + 1) z p.1 p.2⟫ ^ 2 ≤ W ^ 2 := by
      rw [hW2]
      refine hmean.trans ?_
      calc Real.exp (retainedNode hN x p.1 p.2 - s) ^ 2 * (Mq * V) ≤ 4 * (Mq * V) :=
          mul_le_mul_of_nonneg_right hexp2 (mul_nonneg hMq0 hV0)
        _ = _ := rfl
    exact abs_le_of_sq_le_sq' hsq hW0 |> fun h => abs_le.mpr h
  -- the linear form
  have hβ : retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z =
      ∑ p : Fin M × Fin (N + 1), retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r p •
        retainedCmpNodalField prior hN s x (k + 1) z p.1 p.2 :=
    retainedScaledCoefficient_eq_sum hN s x _ Cs _ i r
  have hinner : ⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ =
      ∑ p : Fin M × Fin (N + 1), retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r p *
        ⟪v, retainedCmpNodalField prior hN s x (k + 1) z p.1 p.2⟫ := by
    rw [hβ, inner_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [inner_smul_right]
  have habs : |⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫| ≤
      (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) * W := by
    rw [hinner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : Fin M × Fin (N + 1), |retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r p *
          ⟪v, retainedCmpNodalField prior hN s x (k + 1) z p.1 p.2⟫|
        ≤ ∑ p : Fin M × Fin (N + 1),
          |retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r p| * W := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hnode p) (abs_nonneg _)
      _ = (∑ p : Fin M × Fin (N + 1),
          |retainedCmpScaledWeight hN s x Cs (rhoJ cρ (N + 1)) i r p|) * W :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (retainedCmp_scaledWeight_sum_le hm Cs cρ (by linarith) hS.rho_nonneg i r) hW0
  set β := retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z with hβdef
  set Kc := 8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) with hKc
  have hK0 : 0 ≤ Kc := by have := hS.J_pos; positivity
  have hsq : ⟪v, β⟫ ^ 2 ≤ (Kc * W) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hJ0 : 0 < ((N + 1 : ℕ) : ℝ) := hS.J_pos
  have hb0 := hS.b_pos
  have hS0 : 0 < Cs * Real.exp cρ := by have := hS.S_ge; linarith
  have hcalc : (Kc * W) ^ 2 = (32768 * interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 *
      ((N + 1 : ℕ) : ℝ) ^ 3 * ℓ / b) * V := by
    rw [mul_pow, hW2, hKc, hMq]
    unfold retainedTrajScaleQ
    field_simp
    ring
  have hLam2 : 16 ≤ retainedTrajScaleLam (N + 1) ^ 2 := by
    have := hS.Lam_bounds.1
    nlinarith
  have hLoew : 32768 * interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 *
      ((N + 1 : ℕ) : ℝ) ^ 3 * ℓ / b ≤ retainedTrajScaleLoewner (N + 1) b ℓ Cs cρ := by
    unfold retainedTrajScaleLoewner
    apply div_le_div_of_nonneg_right _ hb0.le
    have hpos : 0 ≤ 2048 * interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 *
        ((N + 1 : ℕ) : ℝ) ^ 3 * ℓ := by
      have := hS.loss
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hLam2 hpos]
  calc ⟪v, β⟫ ^ 2 ≤ (Kc * W) ^ 2 := hsq
    _ = _ := hcalc
    _ ≤ retainedTrajScaleLoewner (N + 1) b ℓ Cs cρ * V :=
        mul_le_mul_of_nonneg_right hLoew hV0


/-- **`eq:scaled-coefficient-bounds` at `ρ_J` for the next update `k + 1`** (`lem:scaled-coefficient-bounds`,
all four bounds, explicit constants).  Hypotheses: the certificates `RetainedCmpCertified … k` of the
Euler look-ahead family and the families `0..k` at the starting point `z`, the scale structure and
`c_ρ ≤ J/20` (so `1 ≤ ρ_J ≤ 21/20`), and the generic loss `ℓ ≥ 16 C(2) + 1`.  The conclusions hold for
every auxiliary index `(ι, r)`; the Loewner bound is `Loewner ≤ 1` in the guards. -/
theorem retainedCmp_scaledCoefficient_bounds (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) (i : Fin M) (r : Fin (N + 1)) :
    ‖retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z‖ ≤
        retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ ∧
      Real.sqrt (clmFrobeniusSq (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
        (k + 1) i r z)) ≤
        2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          ((10 / 3) * retainedTrajScaleHullCov ℓ L) ∧
      |⟪z - Channel.posteriorMean prior s z,
          retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ -
          Channel.operatorTrace (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
            (k + 1) i r z)| ≤
        2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ ∧
      ∀ v : EuclideanSpace ℝ ι,
        ⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ ^ 2 ≤
          retainedTrajScaleLoewner (N + 1) b ℓ Cs cρ * ⟪Channel.posteriorCovariance prior s z v, v⟫ :=
  ⟨retainedCmp_auxCoefficient_norm_le prior hm hS hc1 hcert i r,
    retainedCmp_auxCoefficientDeriv_frob_le prior hm hS hc1 hcert i r,
    retainedCmp_auxCoefficient_signedTrace_le prior hm hS hc1 hcert hp hℓ i r,
    fun v => retainedCmp_auxCoefficient_loewner prior hm hS hc1 hcert i r v⟩

/-- The direction-wise Loewner bound with constant one: `⟨v, β_g⟩² ≤ ⟨C_s v, v⟩` (guard `loewner_le_one`). -/
theorem retainedCmp_auxCoefficient_loewner_le_one (i : Fin M) (r : Fin (N + 1))
    (v : EuclideanSpace ℝ ι) :
    ⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ ^ 2 ≤
      ⟪Channel.posteriorCovariance prior s z v, v⟫ := by
  refine (retainedCmp_auxCoefficient_loewner prior hm hS hc1 hcert i r v).trans ?_
  have hV0 : 0 ≤ ⟪Channel.posteriorCovariance prior s z v, v⟫ :=
    Channel.posteriorCovariance_nonneg prior s z v
  nlinarith [hS.loewner_le_one]

end Scaled

end SqrtDiffusion.RetainedComparison
