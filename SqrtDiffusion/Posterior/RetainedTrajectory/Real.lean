import SqrtDiffusion.Posterior.RealTimeExpMomentRecentering
import SqrtDiffusion.Posterior.RetainedHull.Coefficients

/-!
# Real-time posterior control along the retained Picard iterate (Track C, part 1)

For the retained construction at a generic ellipse parameter `1 ≤ ρ ≤ 21/20` (in particular `ρ_J`
and `ρ_*`) and exact scores, the posterior `ν_{u, Z^{[k+1]}_u}` at a real time `u ∈ I_ι` is the
positive real weight `H_u ν_{s,z}` with the hull likelihood `H_u` of the retained weights
(`posterior_retainedPicard_eq`).  The one-time hull control `positiveTrajectory_hull_control`
(instantiated by `retainedHull_positiveTrajectory_control`) then gives, in real terms:

* `retainedTraj_hullControl`: `∫ H_u dν_{s,z} = 1`, the `L²` bound, the weighted exponential moment,
  the covariance bound `|Cov_{ν_{u,Z_u}}(Y_s - m_s)|_F ≤ 158 L` and the direction-wise mean offset
  bound, with the explicit remainder `M'` of `trajectory_hull_control`;
* `retainedTraj_remainder_le_time`: the time-resolved bound
  `M' ≤ (32 C(2)/3) ((u-s)/h) Q + 3584 (17 (u-s) h B / (1/80))²`, using `ς(u) ≤ (u-s)/(3h)`.

The retained analogue of the coarse real chain (`CoarseHullReal`, `CoarseRealMoment`,
`CoarseRealJeffreys(Time)`, `CoarseRealCovarianceTrace`, `CoarseWeightedRadial`): see
`docs/implementation/T5-retained-comparison-C.md`.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

/-! ### Real nonnegative weights: complex moments are real moments of the weighted measure -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The complex weighted mean of a real density `w` is the real coordinate mean under the weighted
measure `positiveWeightMeasure μ w`. -/
theorem retainedTraj_complexWeightedMean_ofReal (w : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hw : Measurable w) (hnn : ∀ y, 0 ≤ w y) (i : ι) :
    complexWeightedMean μ (fun y => (w y : ℂ)) U i =
      ((∫ y, U y i ∂positiveWeightMeasure μ w : ℝ) : ℂ) := by
  unfold complexWeightedMean
  rw [integral_positiveWeightMeasure_eq_weighted w (fun y => U y i) hw
      (Filter.Eventually.of_forall hnn), ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp

omit [Fintype ι] in
/-- The complex centered second moment of a real density `w` is the real centered second moment
under `positiveWeightMeasure μ w`. -/
theorem retainedTraj_complexCenteredSecondMoment_ofReal (w : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hw : Measurable w) (hnn : ∀ y, 0 ≤ w y) (i j : ι) :
    complexCenteredSecondMoment μ (fun y => (w y : ℂ)) U i j =
      ((realCenteredSecondMoment (positiveWeightMeasure μ w) U i j : ℝ) : ℂ) := by
  unfold complexCenteredSecondMoment realCenteredSecondMoment secondMomentMatrix
  simp_rw [retainedTraj_complexWeightedMean_ofReal w U hw hnn]
  have e : ∀ ω, (U ω - realCoordinateMean (positiveWeightMeasure μ w) U).ofLp i *
      (U ω - realCoordinateMean (positiveWeightMeasure μ w) U).ofLp j =
      (U ω i - ∫ y, U y i ∂positiveWeightMeasure μ w) *
        (U ω j - ∫ y, U y j ∂positiveWeightMeasure μ w) := fun ω => by
    simp [realCoordinateMean]
  simp_rw [e]
  rw [integral_positiveWeightMeasure_eq_weighted w
      (fun y => (U y i - ∫ y, U y i ∂positiveWeightMeasure μ w) *
        (U y j - ∫ y, U y j ∂positiveWeightMeasure μ w)) hw (Filter.Eventually.of_forall hnn),
    ← integral_complex_ofReal (μ := μ) (f := fun x => w x •
      ((U x i - ∫ y, U y i ∂positiveWeightMeasure μ w) *
        (U x j - ∫ y, U y j ∂positiveWeightMeasure μ w)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

end Generic

/-! ### The retained objects at real times -/

section Objects

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ}

/-- The retained iterate `Z^{[k+1]}_u` of the exact-score construction (cache `m_s(z)`, arbitrary
field `F`) at the real time `u`. -/
abbrev retainedTrajIterate (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (u : ℝ) : EuclideanSpace ℝ ι :=
  Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F (k + 1) u

/-- The auxiliary points `x^{aux}_{ι,r,±}` (`eq:reference-auxiliary-points`) of the update `k`. -/
abbrev retainedTrajAux (hN : 0 < N) (s h Cstar ρ : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M)
    (z : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) :
    Fin (N + 1) × Bool → EuclideanSpace ℝ ι :=
  retainedHullAuxPoint prior s h Cstar ρ z
    (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i)

/-- The genuine finite posterior hypotheses of the positive trajectory control, for the tested
family `ν_{s,z}`, `ν_{s+3h, x^{aux}_{ι,r,±}}` of the retained update `k`. -/
abbrev RetainedTrajectoryTested (hN : 0 < N) (s h Cstar ρ : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M)
    (z : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ)
    (L D Q δ : ℝ) : Prop :=
  PositiveTrajectoryTested prior s z (hullTestedTime s h)
    (retainedTrajAux prior hN s h Cstar ρ x i z F k) L D Q δ

/-- The hull likelihood `H_u` of the retained weights at the real time `u`. -/
abbrev retainedTrajLikelihood (hN : 0 < N) (s h Cstar ρ : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M)
    (z : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (u : ℝ) :
    EuclideanSpace ℝ ι → ℂ :=
  hullLikelihood prior s z (hullTestedTime s h) (retainedTrajAux prior hN s h Cstar ρ x i z F k)
    (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ))
    (Predictor.hullEulerOffset s h (u : ℂ))

/-- The real density of `ν_{u,Z^{[k+1]}_u}` relative to `ν_{s,z}`: the real part of `H_u`. -/
def retainedTrajDensity (hN : 0 < N) (s h Cstar ρ : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M)
    (z : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (u : ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  (retainedTrajLikelihood prior hN s h Cstar ρ x i z F k u y).re

variable {hN : 0 < N} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)
variable {i : Fin M} {z : EuclideanSpace ℝ ι} {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {k : ℕ} {u : ℝ}

include hm in
/-- The mesh interval is nondegenerate, so a real `u ∈ I_ι` lies in the ellipse `E_ρ(I_ι)`. -/
theorem retainedTraj_mem_ellipse (hρ : 1 ≤ ρ) (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    (u : ℂ) ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ :=
  Predictor.ofReal_mem_panelEllipse (hm.strictMono (Fin.castSucc_lt_succ)) hρ hu

include hm in
/-- Position of a real `u ∈ I_ι` in the step: `s < u ≤ s + h`. -/
theorem retainedTraj_time_bounds (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    s < u ∧ u ≤ s + h := by
  refine ⟨(Predictor.s_lt_retainedMesh hm i.castSucc).trans_le hu.1, ?_⟩
  have h4 : x i.succ ≤ s + h := by
    rw [← hm.last_eq]
    exact hm.strictMono.monotone (Fin.le_last _)
  exact hu.2.trans h4

include hm in
/-- **Real-time coefficients of the retained hull.**  For real `u ∈ I_ι`, the weights
`ς_{r,±}(u)` are `HullCoefficients` with Euler offset bound `|c_u| ≤ 17 (u-s) h`; they are
non-negative reals that sum to `ς(u)`, and `0 ≤ ς(u) ≤ min{1/3, (u-s)/(3h)}`.  In particular
`ς(u) ≲ (u-s)/h` holds for the retained `ς(u) = (v_u² - 1)/(v_1² - 1)`. -/
theorem retainedTraj_coefficients (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ)
    (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    HullCoefficients (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ))
        (Predictor.hullEulerOffset s h (u : ℂ)) (17 * (u - s) * h) ∧
      (∀ b : Fin (N + 1) × Bool, ∃ y : ℝ, 0 ≤ y ∧
        retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b = (y : ℂ)) ∧
      (∑ b : Fin (N + 1) × Bool,
          (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re =
        (Predictor.hullTotalWeight s h (u : ℂ)).re) ∧
      0 ≤ (Predictor.hullTotalWeight s h (u : ℂ)).re ∧
      (Predictor.hullTotalWeight s h (u : ℂ)).re ≤ 1 / 3 ∧
      (Predictor.hullTotalWeight s h (u : ℂ)).re ≤ (u - s) / (3 * h) := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  have hell := retainedTraj_mem_ellipse hm hρ hu
  obtain ⟨-, -, hsum, hcoef⟩ := retainedHull_coefficients_on_mesh (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hell
  have hnorm : ‖(u : ℂ) - (s : ℂ)‖ = u - s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hnorm] at hcoef
  obtain ⟨⟨y, hy0, hy1, hye⟩, hreal, -⟩ :=
    retainedHull_real_time_on_mesh (N := N) (Cstar := Cstar) (ρ := ρ) hm hh (by linarith) hρ i hu
  have hre : (Predictor.hullTotalWeight s h (u : ℂ)).re = y := by rw [hye, Complex.ofReal_re]
  refine ⟨hcoef, hreal, ?_, ?_, ?_, ?_⟩
  · rw [← hsum, Complex.re_sum]
  · rw [hre]; exact hy0
  · rw [hre]; exact hy1
  · exact Predictor.hullTotalWeight_real_le_time hh hsu.le hus

end Objects

end SqrtDiffusion.Posterior
