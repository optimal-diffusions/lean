import SqrtDiffusion.Parameters.CoarseTrajectoryScale

/-! # The coarse-scale record with the exponent `θ` of the exponential moment bound as a parameter

`Parameters.CoarseTrajectoryScale J b d₁ h L C_*` (the scalar identities of the schedule; the level `16 d₁` enters only
through `Dbar_le`) is unchanged.  The exponent `θ ∈ [θ_lo, 1/32]` of the exponential moment bound
`eq:exp-moment` is carried by the extension `CoarseTrajectoryScale θ J b d₁ h L C_*`, whose two extra fields are
the range of `θ` used by the logarithmic guards of the hull layer (`tilt_guard`, `epsilon_sq_guard`, … at
`θ' = 2θ/5 ≥ 4 · 10⁻⁷`).  The schedule supplies the parent record exactly as before, and the range is a hypothesis on
`θ` alone (the instance of `lem:forward-posterior-moments` has `θ = 1/628320`, see `T5-exp-generic.md`). -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG

/-- The lower end `10⁻⁶` of the admissible range of the exponent. -/
def thetaLo : ℝ := 1 / 1000000

theorem thetaLo_pos : 0 < thetaLo := by unfold thetaLo; norm_num

/-- `CoarseTrajectoryScale` with the exponent range. -/
structure CoarseTrajectoryScale (θ : ℝ) (J : ℕ) (b d1 h L Cstar : ℝ) : Prop
    extends SqrtDiffusion.Parameters.CoarseTrajectoryScale J b d1 h L Cstar where
  theta_lo : thetaLo ≤ θ
  theta_hi : θ ≤ 1 / 32

theorem CoarseTrajectoryScale.theta_pos {θ : ℝ} {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale θ J b d1 h L Cstar) : 0 < θ :=
  lt_of_lt_of_le thetaLo_pos p.theta_lo

/-- The parent record is recovered by a coercion, so a record with an exponent range can be handed to every lemma
about `Parameters.CoarseTrajectoryScale`. -/
instance {θ : ℝ} {J : ℕ} {b d1 h L Cstar : ℝ} :
    CoeOut (CoarseTrajectoryScale θ J b d1 h L Cstar)
      (SqrtDiffusion.Parameters.CoarseTrajectoryScale J b d1 h L Cstar) :=
  ⟨CoarseTrajectoryScale.toCoarseTrajectoryScale⟩

/-- A parent record with an exponent in the range gives the extension. -/
theorem CoarseTrajectoryScale.mk' {θ : ℝ} {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : SqrtDiffusion.Parameters.CoarseTrajectoryScale J b d1 h L Cstar)
    (hlo : thetaLo ≤ θ) (hhi : θ ≤ 1 / 32) : CoarseTrajectoryScale θ J b d1 h L Cstar :=
  { p with theta_lo := hlo, theta_hi := hhi }

end SqrtDiffusion.RhoJ.ExpG
