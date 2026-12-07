import SqrtDiffusion.Predictor.RhoJ.ExactComparison

set_option linter.unusedSectionVars false

/-!
# The Loewner bound for the scaled Chebyshev coefficients at `ρ_J`

The last bound of `eq:scaled-coefficient-bounds`, `β_g β_gᵀ ⪯ (𝔏_1^C/𝔏_2) C_s`, is obtained
direction by direction: the directional bound of the centered field at the real Lobatto nodes
(from the starting posterior covariance, `coarseHullField_directional_sq_le`) passes through the
DCT-I coefficient with the factor `ρ_J^r ≤ e^{c_ρ}`, which is why the scalar `ρ_J^r` carries no
analytic continuation.
-/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution Posterior Parameters Predictor
variable {ι : Type*} [Fintype ι]
variable (cρ : ℝ) {J : ℕ} [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

/-- Directional bound of one scaled DCT-I coefficient of the centered field of a hull curve:
`ρ_J^r |⟪e, c_{ι,r}⟫| ≤ 54 √(512 C(2) Q ⟪e, C_s e⟫)`. -/
theorem rhoJ_coarseCoefficient_directional_le (Cstar : ℝ)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80)
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / (1/80))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) (e : EuclideanSpace ℝ ι) (q r : Fin J) :
    (rhoJ cρ J)^r.val * |⟪e, coarseCoefficient hJ
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (coarseHullCurve prior J s h z d q)) q r⟫| ≤
      54 * Real.sqrt (512 * interpolationRemainderConstant 2 * Q *
        ⟪e, Channel.posteriorCovariance prior s z e⟫) := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N+1 := ⟨J-1, by omega⟩
  have hN : 0 < N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s hh q)
  set M := Real.sqrt (512 * interpolationRemainderConstant 2 * Q *
    ⟪e, Channel.posteriorCovariance prior s z e⟫) with hM
  let samples := directCoarseSamples hJ s h (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) (coarseHullCurve prior (N+1) s h z d q) q
  let v : Fin (N+1) → ℝ := fun j => ⟪e, samples j⟫
  have hnode : ∀ j, ‖v j‖ ≤ M := by
    intro j
    have hmem : ((lobattoNode (N+1) hJ (directCoarseEndpoint (N+1) s h q.castSucc)
        (directCoarseEndpoint (N+1) s h q.succ) j : ℝ) : ℂ) ∈
        panelEllipse (directCoarseEndpoint (N+1) s h q.castSucc)
          (directCoarseEndpoint (N+1) s h q.succ) (rhoJ cρ (N+1)) :=
      ofReal_mem_panelEllipse hab (rhoJ_ge_one cρ (N+1)) (lobattoNode_mem hJ _ _ hab.le j)
    have hs := coarseHullField_directional_sq_le cρ prior (N+1) s h Cstar z d q (by omega) hh h3 hC hT
      hc heps e hmem
    have hfield : coarseHullField cρ prior (N+1) s h Cstar z d q
        ((lobattoNode (N+1) hJ (directCoarseEndpoint (N+1) s h q.castSucc)
          (directCoarseEndpoint (N+1) s h q.succ) j : ℝ) : ℂ) =
        realEuclideanComplexification (samples j) := by
      unfold samples directCoarseSamples
      apply coarseHullField_real cρ prior (N+1) s h z d q Cstar (by omega) hh (by linarith)
      apply hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
        (rhoJ_ge_one cρ (N+1)) (rhoJ_le_21_20 cρ (N+1)) q
      exact hmem
    rw [hfield, complexDirectionalProjection_complexification, Complex.norm_real] at hs
    exact Real.le_sqrt_of_sq_le hs
  have hm := map_lobattoChebyshevCoefficient (innerSL ℝ e).toLinearMap samples r
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hm
  have hb := rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_54 cρ (N+1) hN rfl v hnode r
  have hco : ⟪e, coarseCoefficient hJ
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (coarseHullCurve prior (N+1) s h z d q)) q r⟫ = lobattoChebyshevCoefficient N v r := by
    simp only [coarseCoefficient, Fin.cast_eq_self]
    exact hm
  rw [hco]
  simpa only [Real.norm_eq_abs] using hb


omit hJ in
theorem posteriorCovariance_quadratic_nonneg (e : EuclideanSpace ℝ ι) :
    0 ≤ ⟪e, Channel.posteriorCovariance prior s z e⟫ := by
  rw [← integral_sq_inner_fluctuation_eq_quadratic prior s z e]
  exact integral_nonneg fun y => sq_nonneg _

variable (Cstar eps L b d1 : ℝ) (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) (heps : 0 < eps) (hepsL : eps ≤ L)
variable (m : ℕ) (hm : m ≤ J)

include p h3 hC heps hepsL hm in
/-- **Loewner bound for the scaled Chebyshev coefficients** (`eq:scaled-coefficient-bounds`, last
bound, at `ρ_J`): for every iterate `n ≤ m`, panel `ι` and mode `r`, with
`β = C_* J² ρ_J^r c_{ι,r}^{[n]}` the scaled coefficient of the next update,
`⟪e, β⟫² ≤ 54² C_*² J⁴ · 512 C(2) · Q · ⟪e, C_s e⟫`, `Q = 16 J³/𝔏₂`; that is,
`β βᵀ ⪯ (C J⁷/𝔏₂) C_s` with an absolute constant `C` and `C_*` fixed. -/
theorem rhoJ_scaledCoefficient_loewner
    (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m) (n : ℕ) (hn : n ≤ m) (q r : Fin J)
    (e : EuclideanSpace ℝ ι) :
    ⟪e, ((Cstar*(J:ℝ)^2*(rhoJ cρ J)^r.val) • coarsePicardCoefficient prior hJ s h z n q r)⟫^2 ≤
      ((54*Cstar*(J:ℝ)^2)^2*(512*interpolationRemainderConstant 2*coarseTrajectoryQ J b)) *
        ⟪e, Channel.posteriorCovariance prior s z e⟫ := by
  have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC
    heps hepsL hm n hn
  have hb := rhoJ_coarseCoefficient_directional_le cρ prior hJ s h z Cstar
    (coarsePriorCoefficient prior hJ s h z n) p.step_pos h3 hC hfam p.tilt_guard p.epsilon_sq_guard e q r
  rw [← coarsePicardCoefficient_eq_hull_samples prior hJ s h z p.step_pos n q r] at hb
  have hQ := posteriorCovariance_quadratic_nonneg prior s z e
  have hC0 : 0 ≤ Cstar := by linarith
  have hc2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hQp : 0 ≤ coarseTrajectoryQ J b := p.Q_pos.le
  rw [inner_smul_right, mul_pow]
  have hr : 0 ≤ Cstar*(J:ℝ)^2 := by positivity
  have hρ := rhoJ_pos cρ J
  set X := 512 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b *
    ⟪e, Channel.posteriorCovariance prior s z e⟫ with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : |(Cstar*(J:ℝ)^2*(rhoJ cρ J)^r.val)| * |⟪e, coarsePicardCoefficient prior hJ s h z n q r⟫| ≤
      Cstar*(J:ℝ)^2*(54*Real.sqrt X) := by
    rw [abs_of_nonneg (by positivity), mul_assoc]
    calc _ = Cstar*(J:ℝ)^2*((rhoJ cρ J)^r.val*|⟪e, coarsePicardCoefficient prior hJ s h z n q r⟫|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hr
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← abs_mul] at h2
  calc (Cstar*(J:ℝ)^2*(rhoJ cρ J)^r.val)^2 * ⟪e, coarsePicardCoefficient prior hJ s h z n q r⟫^2
      = (Cstar*(J:ℝ)^2*(rhoJ cρ J)^r.val * ⟪e, coarsePicardCoefficient prior hJ s h z n q r⟫)^2 := by
        ring
    _ = (|Cstar*(J:ℝ)^2*(rhoJ cρ J)^r.val * ⟪e, coarsePicardCoefficient prior hJ s h z n q r⟫|)^2 :=
        (sq_abs _).symm
    _ ≤ (Cstar*(J:ℝ)^2*(54*Real.sqrt X))^2 := h2
    _ = (54*Cstar*(J:ℝ)^2)^2 * X := by
        have hs := Real.sq_sqrt hX0
        calc (Cstar*(J:ℝ)^2*(54*Real.sqrt X))^2 = (54*Cstar*(J:ℝ)^2)^2 * (Real.sqrt X)^2 := by ring
          _ = _ := by rw [hs]
    _ = _ := by rw [hX]; ring

end SqrtDiffusion.RhoJ
