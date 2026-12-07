import SqrtDiffusion.Algorithm.Execution.FineTrajectoryField

/-! # Displacement, mean, covariance and moment induction of the exact-score fine step (T4 / F3)

Source: `lem:single-panel-fine`, the inductive paragraph ("We now induct over the iterates ..."):
if the starting point satisfies `eq:local-moments` (`LocalMoments prior s z c C d₁`), then for every
`k`, on the whole ellipse `E_ρ([s, s+h])` (complex `u`, including its extension before `s`),

* `|Z^{[k]}_u - Z^E(u)| ≤ K |u-s|² d₁^{3/2}`        (`eq:single-panel-fine-displacement`),
* `|f^{[k]}(u)| ≤ 2A |u-s| d₁^{3/2}`                  (mean bound `eq:local-bounds` on the iterate),
* `|C_u(Z^{[k]}_u)|_F ≤ D d₁`                          (covariance bound along the iterate),
* `f^{[k]}` is analytic on `E_ρ([s,s+h])` with boundary bound `M = 4 A h d₁^{3/2}`,

and, at real `t ∈ [s,s+h]`, the same for the genuine posterior at the real iterate, together with the
exponential moment bound `eq:exp-moment` at `ν_{t, Z^{[k]}_t}` (constants `(c/72, (18+c) C)`).

Everything is explicit.  `A, B, D` are `fineLocalMean{Time,Space}Constant c C`, `fineLocalCovConstant c C`,
and the numerical regime (no `≲_log`) is the structure `FineRegime`:

* `h d₁ ≤ c₁/2` (so the whole ellipse, `ρ ≤ 21/20`, lies in the time neighbourhood),
* `2 B K h d₁ ≤ A` (closes the mean bound along the iterates),
* `4 K (h d₁)² ≤ c₁` (the displacement stays in the spatial ball `|Δ| ≤ c₁/√d₁`),

with `K = fineDisplacementConstant c C J = 432 A J³`.  They are the explicit form of `J³ h d₁ ≪ 1`.
Nothing is assumed beyond `LocalMoments`. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The displacement constant `K = 432 A J³`, `A = fineLocalMeanTimeConstant c C`:
`‖Z^{[k]}_u - Z^E(u)‖ ≤ K ‖u - s‖² d₁^{3/2}`. -/
def fineDisplacementConstant (c C : ℝ) (J : ℕ) : ℝ :=
  432 * fineLocalMeanTimeConstant c C * (J : ℝ) ^ 3

/-- The explicit numerical regime of the fine induction (the manuscript's `J³ h d₁ ≪ 1`). -/
structure FineRegime (c C d1 h : ℝ) (J : ℕ) : Prop where
  c_pos : 0 < c
  C_one : 1 ≤ C
  d1_one : 1 ≤ d1
  h_pos : 0 < h
  margin : h * d1 ≤ fineLocalRadius c C / 2
  mean : 2 * fineLocalMeanSpaceConstant c C * fineDisplacementConstant c C J * (h * d1) ≤
    fineLocalMeanTimeConstant c C
  radius : 4 * fineDisplacementConstant c C J * (h * d1) ^ 2 ≤ fineLocalRadius c C

theorem fineLocalMeanTimeConstant_pos {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    0 < fineLocalMeanTimeConstant c C := by
  unfold fineLocalMeanTimeConstant
  have h1 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h2 : 0 < Real.sqrt C := Real.sqrt_pos.2 (by linarith)
  positivity

theorem fineLocalMeanSpaceConstant_nonneg {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    0 ≤ fineLocalMeanSpaceConstant c C := by
  unfold fineLocalMeanSpaceConstant
  have : 0 ≤ C := by linarith
  positivity

theorem fineLocalCovConstant_nonneg {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    0 ≤ fineLocalCovConstant c C := by
  unfold fineLocalCovConstant
  have : 0 ≤ C := by linarith
  positivity

theorem fineDisplacementConstant_nonneg {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (J : ℕ) :
    0 ≤ fineDisplacementConstant c C J := by
  unfold fineDisplacementConstant
  have := fineLocalMeanTimeConstant_pos hc hC
  positivity

section Scalar
variable {c C d1 h : ℝ}

/-- A displacement of size `K t² d₁^{3/2}` with `t ≤ 2h` stays in the spatial ball `c₁/√d₁`. -/
theorem fine_radius_of_disp (reg : FineRegime c C d1 h J) {t δ : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * h)
    (hδ : δ ≤ fineDisplacementConstant c C J * t ^ 2 * (d1 * Real.sqrt d1)) :
    δ ≤ fineLocalRadius c C / Real.sqrt d1 := by
  have hd0 : 0 < d1 := by linarith [reg.d1_one]
  have hs : 0 < Real.sqrt d1 := Real.sqrt_pos.2 hd0
  have hss : Real.sqrt d1 * Real.sqrt d1 = d1 := Real.mul_self_sqrt hd0.le
  have hK := fineDisplacementConstant_nonneg reg.c_pos reg.C_one J
  rw [le_div_iff₀ hs]
  have h1 : t ^ 2 ≤ (2 * h) ^ 2 := by gcongr
  calc δ * Real.sqrt d1 ≤ fineDisplacementConstant c C J * t ^ 2 * (d1 * Real.sqrt d1) *
        Real.sqrt d1 := by gcongr
    _ ≤ fineDisplacementConstant c C J * (2 * h) ^ 2 * (d1 * Real.sqrt d1) * Real.sqrt d1 := by
        gcongr
    _ = 4 * fineDisplacementConstant c C J * (h * d1) ^ 2 := by
        have : fineDisplacementConstant c C J * (2 * h) ^ 2 * (d1 * Real.sqrt d1) * Real.sqrt d1 =
            fineDisplacementConstant c C J * (2 * h) ^ 2 * d1 * (Real.sqrt d1 * Real.sqrt d1) := by
          ring
        rw [this, hss]
        ring
    _ ≤ fineLocalRadius c C := reg.radius

/-- The mean bound `A t d₁^{3/2} + B δ d₁` along an iterate closes at `2 A t d₁^{3/2}`. -/
theorem fine_mean_of_disp (reg : FineRegime c C d1 h J) {t δ : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * h)
    (hδ : δ ≤ fineDisplacementConstant c C J * t ^ 2 * (d1 * Real.sqrt d1)) :
    fineLocalMeanTimeConstant c C * t * (d1 * Real.sqrt d1) + fineLocalMeanSpaceConstant c C * δ * d1 ≤
      2 * fineLocalMeanTimeConstant c C * t * (d1 * Real.sqrt d1) := by
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hB := fineLocalMeanSpaceConstant_nonneg reg.c_pos reg.C_one
  have hK := fineDisplacementConstant_nonneg reg.c_pos reg.C_one J
  have hP : 0 ≤ t * (d1 * Real.sqrt d1) := by positivity
  have hBKt : fineLocalMeanSpaceConstant c C * fineDisplacementConstant c C J * t * d1 ≤
      fineLocalMeanTimeConstant c C := by
    calc fineLocalMeanSpaceConstant c C * fineDisplacementConstant c C J * t * d1
        ≤ fineLocalMeanSpaceConstant c C * fineDisplacementConstant c C J * (2 * h) * d1 := by
          gcongr
      _ = 2 * fineLocalMeanSpaceConstant c C * fineDisplacementConstant c C J * (h * d1) := by ring
      _ ≤ _ := reg.mean
  have h1 : fineLocalMeanSpaceConstant c C * δ * d1 ≤
      fineLocalMeanSpaceConstant c C * (fineDisplacementConstant c C J * t ^ 2 *
        (d1 * Real.sqrt d1)) * d1 := by gcongr
  have h2 : fineLocalMeanSpaceConstant c C * (fineDisplacementConstant c C J * t ^ 2 *
        (d1 * Real.sqrt d1)) * d1 =
      (t * (d1 * Real.sqrt d1)) * (fineLocalMeanSpaceConstant c C * fineDisplacementConstant c C J *
        t * d1) := by ring
  have h3 : (t * (d1 * Real.sqrt d1)) * (fineLocalMeanSpaceConstant c C *
      fineDisplacementConstant c C J * t * d1) ≤ (t * (d1 * Real.sqrt d1)) *
      fineLocalMeanTimeConstant c C := mul_le_mul_of_nonneg_left hBKt hP
  nlinarith

end Scalar

section Continued
variable {c C d1 h ρ : ℝ} (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- On the ellipse, a curve within the displacement bound of the Euler curve has parameter
`(u - s, Z_u - Z^E(u))` in the local neighbourhood of `lem:local-posterior`. -/
theorem fineTrajectory_param_mem (reg : FineRegime c C d1 h J) (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 21 / 20)
    (Z : ℂ → EuclideanSpace ℂ ι)
    (hZ : ∀ u ∈ panelEllipse s (s + h) ρ, ‖Z u - complexEulerCurve s (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z)) u‖ ≤
        fineDisplacementConstant c C J * ‖u - (s : ℂ)‖ ^ 2 * (d1 * Real.sqrt d1))
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) :
    ((u - (s : ℂ), Z u - complexEulerCurve s (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z)) u) :
        EulerTiltParameter ι) ∈ fineLocalDomain (ι := ι) (fineLocalRadius c C) d1 := by
  have hd0 : 0 < d1 := by linarith [reg.d1_one]
  have hmargin := fineEllipse_margin_of_half reg.h_pos hρ2 hρ1 hd0 reg.margin
  refine ⟨panelEllipse_time_mem reg.h_pos hρ1 hd0 hmargin hu, ?_⟩
  have hb := panelEllipse_norm_sub_left_le (by linarith [reg.h_pos] : s < s + h) hρ1 hu
  rw [show s + h - s = h by ring] at hb
  have h2 := fineEllipseConstant_le_two hρ2 hρ1
  exact fine_radius_of_disp reg (norm_nonneg _)
    (hb.trans (by nlinarith [reg.h_pos])) (hZ u hu)

/-- The centered field of a curve within the displacement bound of the Euler curve
(`f(u) = F^C_u(Z_u) - e^{u-s} m_s(z)`) obeys the mean bound `2A |u-s| d₁^{3/2}` on the ellipse. -/
theorem fineTrajectory_mean_bound
    (reg : FineRegime c C d1 h J) (hm : LocalMoments prior s z c C d1)
    (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 21 / 20) (Z : ℂ → EuclideanSpace ℂ ι)
    (hZ : ∀ u ∈ panelEllipse s (s + h) ρ, ‖Z u - complexEulerCurve s (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z)) u‖ ≤
        fineDisplacementConstant c C J * ‖u - (s : ℂ)‖ ^ 2 * (d1 * Real.sqrt d1))
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineCenteredFieldC (fineContinuedField prior s z) s
        (realEuclideanComplexification (Channel.posteriorMean prior s z)) Z u‖ ≤
      2 * fineLocalMeanTimeConstant c C * ‖u - (s : ℂ)‖ * (d1 * Real.sqrt d1) ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z
      (u - (s : ℂ), Z u - complexEulerCurve s (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z)) u)) ≤
      fineLocalCovConstant c C * d1 := by
  have hp := fineTrajectory_param_mem prior s z reg hρ1 hρ2 Z hZ hu
  obtain ⟨h1, h2⟩ := fineLocal_bounds prior s z reg.c_pos reg.C_one reg.d1_one hm hp
  refine ⟨?_, h2⟩
  have hb := panelEllipse_norm_sub_left_le (by linarith [reg.h_pos] : s < s + h) hρ1 hu
  rw [show s + h - s = h by ring] at hb
  have h2c := fineEllipseConstant_le_two hρ2 hρ1
  have hc : ‖u - (s : ℂ)‖ ≤ 2 * h := hb.trans (by nlinarith [reg.h_pos])
  have hm' := fine_mean_of_disp reg (norm_nonneg (u - (s : ℂ))) hc (hZ u hu)
  refine le_trans ?_ hm'
  exact h1

/-- **Analyticity of the centered field on the ellipse**, with the sup bound
`M = 4 A h d₁^{3/2}`: `AnalyticOnBernsteinEllipse` (open neighbourhood, differentiability, bound). -/
theorem fineTrajectory_analytic
    (reg : FineRegime c C d1 h J) (hm : LocalMoments prior s z c C d1)
    (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 21 / 20) (Z : ℂ → EuclideanSpace ℂ ι)
    (hZd : Differentiable ℂ Z)
    (hZ : ∀ u ∈ panelEllipse s (s + h) ρ, ‖Z u - complexEulerCurve s (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z)) u‖ ≤
        fineDisplacementConstant c C J * ‖u - (s : ℂ)‖ ^ 2 * (d1 * Real.sqrt d1)) :
    AnalyticOnBernsteinEllipse s (s + h) ρ
      (4 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1))
      (fineCenteredFieldC (fineContinuedField prior s z) s
        (realEuclideanComplexification (Channel.posteriorMean prior s z)) Z) := by
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  set m' := realEuclideanComplexification (Channel.posteriorMean prior s z) with hm'
  set g : ℂ → EulerTiltParameter ι := fun u => (u - (s : ℂ), Z u -
    complexEulerCurve s (realEuclideanComplexification z) m' u) with hg
  have hgd : Differentiable ℂ g :=
    (differentiable_id.sub_const _).prodMk
      (hZd.sub (differentiable_complexEulerCurve s _ _))
  have hmean := (fineLocal_differentiableOn prior s z reg.c_pos reg.C_one reg.d1_one hm).2.2.1
  set U : Set ℂ := g ⁻¹' eulerTiltWorkingDomain (ι := ι) (C * d1) c with hU
  have hUo : IsOpen U := (isOpen_eulerTiltWorkingDomain _ _).preimage hgd.continuous
  have hfd : DifferentiableOn ℂ (fineCenteredFieldC (fineContinuedField prior s z) s m' Z) U := by
    have h1 : DifferentiableOn ℂ (fun u => channelComplexTiltMean prior s z (g u)) U :=
      hmean.comp hgd.differentiableOn (fun u hu => hu)
    have h2 : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u - (s : ℂ)) • m') U :=
      (((differentiable_id.sub_const _).cexp).smul_const m').differentiableOn
    exact h1.sub h2
  have hsub : joukowskiFilledEllipse s (s + h) ρ ⊆ U := by
    rw [joukowskiFilledEllipse_eq_panelEllipse]
    intro u hu
    exact fineLocalDomain_subset_working reg.c_pos reg.C_one reg.d1_one
      (fineTrajectory_param_mem prior s z reg hρ1 hρ2 Z hZ hu)
  refine AnalyticOnBernsteinEllipse.of_filled_bound hρ1 hUo hfd hsub ?_
  intro u hu
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
  have hb := panelEllipse_norm_sub_left_le (by linarith [reg.h_pos] : s < s + h) hρ1 hu
  rw [show s + h - s = h by ring] at hb
  have h2c := fineEllipseConstant_le_two hρ2 hρ1
  have hc : ‖u - (s : ℂ)‖ ≤ 2 * h := hb.trans (by nlinarith [reg.h_pos])
  have hA := fineLocalMeanTimeConstant_pos reg.c_pos reg.C_one
  refine (fineTrajectory_mean_bound prior s z reg hm hρ1 hρ2 Z hZ hu).1.trans ?_
  have hP : 0 ≤ 2 * fineLocalMeanTimeConstant c C * (d1 * Real.sqrt d1) := by positivity
  calc 2 * fineLocalMeanTimeConstant c C * ‖u - (s : ℂ)‖ * (d1 * Real.sqrt d1)
      = (2 * fineLocalMeanTimeConstant c C * (d1 * Real.sqrt d1)) * ‖u - (s : ℂ)‖ := by ring
    _ ≤ (2 * fineLocalMeanTimeConstant c C * (d1 * Real.sqrt d1)) * (2 * h) :=
        mul_le_mul_of_nonneg_left hc hP
    _ = 4 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by ring

end Continued

section Induction
variable {c C d1 h ρ : ℝ} (hJ : 2 ≤ J) (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- **`eq:single-panel-fine-displacement`, by induction on `k`** (complex `u` on the whole
ellipse `E_ρ([s,s+h])`, `1.04 ≤ ρ ≤ 21/20`; this covers `ρ_* = 26/25`).  The `k`-th iterate of the
continued field is within `K ‖u - s‖² d₁^{3/2}` of the complex Euler curve, `K = 432 A J³`. -/
theorem fineTrajectory_displacement 
    (reg : FineRegime c C d1 h J) (hm : LocalMoments prior s z c C d1)
    (hρ1 : (1.04 : ℝ) ≤ ρ) (hρ2 : ρ ≤ 21 / 20) (k : ℕ) :
    ∀ u ∈ panelEllipse s (s + h) ρ,
      ‖finePicardC hJ s h (realEuclideanComplexification z)
          (realEuclideanComplexification (Channel.posteriorMean prior s z))
          (fineContinuedField prior s z) k u -
        complexEulerCurve s (realEuclideanComplexification z)
          (realEuclideanComplexification (Channel.posteriorMean prior s z)) u‖ ≤
        fineDisplacementConstant c C J * ‖u - (s : ℂ)‖ ^ 2 * (d1 * Real.sqrt d1) := by
  have hρ1' : 1 ≤ ρ := by norm_num at hρ1; linarith
  induction k with
  | zero =>
    intro u _
    have hK := fineDisplacementConstant_nonneg reg.c_pos reg.C_one J
    have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
    simp only [finePicardC, sub_self, norm_zero]
    positivity
  | succ k ih =>
    intro u hu
    have hf := fineTrajectory_analytic prior s z reg hm hρ1' hρ2
      (finePicardC hJ s h (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z))
        (fineContinuedField prior s z) k)
      (differentiable_finePicardC hJ s h _ _ _ k) ih
    have hb := norm_finePicardC_succ_sub_euler_le_of_cache hJ s reg.h_pos
      (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z))
      (fineContinuedField prior s z) (fineContinuedField_cache prior s z) k hρ1 hf hu
    refine hb.trans (le_of_eq ?_)
    unfold fineDisplacementConstant
    have hh : h ≠ 0 := reg.h_pos.ne'
    field_simp
    ring

/-- **The bounds along every iterate on the ellipse** (displacement, mean, covariance and the
parameter in the local neighbourhood), for the canonical complex iterates. -/
theorem fineTrajectory_ellipse_bounds 
    (reg : FineRegime c C d1 h J) (hm : LocalMoments prior s z c C d1)
    (hρ1 : (1.04 : ℝ) ≤ ρ) (hρ2 : ρ ≤ 21 / 20) (k : ℕ) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineIterateComplex prior hJ s h z k u -
        complexEulerCurve s (realEuclideanComplexification z)
          (realEuclideanComplexification (Channel.posteriorMean prior s z)) u‖ ≤
      fineDisplacementConstant c C J * ‖u - (s : ℂ)‖ ^ 2 * (d1 * Real.sqrt d1) ∧
    ‖fineCenteredFieldC (fineContinuedField prior s z) s
        (realEuclideanComplexification (Channel.posteriorMean prior s z))
        (fineIterateComplex prior hJ s h z k) u‖ ≤
      2 * fineLocalMeanTimeConstant c C * ‖u - (s : ℂ)‖ * (d1 * Real.sqrt d1) ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z
      (u - (s : ℂ), fineIterateComplex prior hJ s h z k u -
        complexEulerCurve s (realEuclideanComplexification z)
          (realEuclideanComplexification (Channel.posteriorMean prior s z)) u)) ≤
      fineLocalCovConstant c C * d1 := by
  have hρ1' : 1 ≤ ρ := by norm_num at hρ1; linarith
  have hEq : fineIterateComplex prior hJ s h z k = finePicardC hJ s h
      (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z))
      (fineContinuedField prior s z) k :=
    funext fun u => fineIterateComplex_eq_finePicardC_continued prior hJ s h reg.h_pos z k u
  have hdisp := fineTrajectory_displacement prior hJ s z reg hm hρ1 hρ2 k
  rw [hEq]
  have hmb := fineTrajectory_mean_bound prior s z reg hm hρ1' hρ2 _ hdisp hu
  exact ⟨hdisp u hu, hmb.1, hmb.2⟩

/-- **Analyticity of the centered field of the canonical iterate** on `E_ρ([s,s+h])`, with sup
bound `4 A h d₁^{3/2}`, for every `k`. -/
theorem fineTrajectory_analytic_iterate 
    (reg : FineRegime c C d1 h J) (hm : LocalMoments prior s z c C d1)
    (hρ1 : (1.04 : ℝ) ≤ ρ) (hρ2 : ρ ≤ 21 / 20) (k : ℕ) :
    AnalyticOnBernsteinEllipse s (s + h) ρ
      (4 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1))
      (fineCenteredFieldC (fineContinuedField prior s z) s
        (realEuclideanComplexification (Channel.posteriorMean prior s z))
        (fineIterateComplex prior hJ s h z k)) := by
  have hρ1' : 1 ≤ ρ := by norm_num at hρ1; linarith
  have hEq : fineIterateComplex prior hJ s h z k = finePicardC hJ s h
      (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z))
      (fineContinuedField prior s z) k :=
    funext fun u => fineIterateComplex_eq_finePicardC_continued prior hJ s h reg.h_pos z k u
  rw [hEq]
  exact fineTrajectory_analytic prior s z reg hm hρ1' hρ2 _
    (differentiable_finePicardC hJ s h _ _ _ k)
    (fineTrajectory_displacement prior hJ s z reg hm hρ1 hρ2 k)

end Induction

end SqrtDiffusion.Algorithm.Execution
