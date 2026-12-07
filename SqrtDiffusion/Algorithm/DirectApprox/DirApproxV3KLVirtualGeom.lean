import SqrtDiffusion.Posterior.RealGeometricPosterior
import SqrtDiffusion.Posterior.RealGeometricCovariance
import SqrtDiffusion.Tests.PosteriorMomentMatrixIntegral
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian

/-!
# `lem:wide-to-narrow`: the second moment `A*` along the chord from the Euler look-ahead point to a wide auxiliary point

`docs/implementation/T5-v3-virtual.md`.  Manuscript: `top_down_proof.tex`, `lem:wide-to-narrow` (the auxiliary points formed with `ρ_J` are interpolations
`x_{ρ_J} = Z^E(u₊) + θ_r (x_{ρ_*} - Z^E(u₊))`, `θ_r = (ρ_J/ρ_*)^r ∈ [0,1]`, of the Euler look-ahead point and the point formed with `ρ_*`, and the second moment
`A*` (`eq:virtual-second-moment`) at the interpolated point is dominated by the corresponding interpolation of the endpoint second moments).

* `secondMoment_geometric_interpolation_loewner`: the **Loewner-order** (positive semidefinite) form of the manuscript's conclusion, for equivalent probability laws
  `μ, ν` with `squaredHellinger μ ν ≤ 1/16`: the second moment matrix of the normalized geometric interpolation `μ.tilted (θ llr ν μ)` satisfies
  `M_{P_θ} ⪯ (4/3)((1-θ) M_μ + θ M_ν)`.
* `testedSecondMoment_chord_loewner`: the same for `A*_{u,x} = testedSecondMomentMatrix` along a spatial chord, i.e. `A*_{(1-θ)a+θb} ⪯ (4/3)((1-θ)A*_a + θ A*_b)`.
* `sqrt_secondMoment_geometric_interpolation_le`: the Frobenius-norm form, with second moment matrix (about a fixed centre `U`) of norm at most
  `(4/3)((1-θ)|M_μ|_F + θ|M_ν|_F)`.  It is proved directly from the same pointwise density domination as the Loewner form, not deduced from it (that deduction would need
  `0 ⪯ A ⪯ B → |A|_F ≤ |B|_F`, i.e. nonnegativity of `tr(AB)` for positive semidefinite `A`, `B`, which is not available here).
* `sqrt_testedSecondMoment_chord_le`: the same for `A*_{u,x} = testedSecondMomentMatrix` along a spatial chord (the posterior at `(1-θ)a + θ b` is the geometric
  interpolation of the posteriors at `a`, `b`, `posterior_geometric_interpolation_eq`).
* `rhoJ_aux_eq_chord`: the auxiliary point formed with `ρ_J` is the chord point of parameter `θ_r = (ρ_J/ρ_*)^r`.

Deviation from the manuscript (documented): the manuscript bounds the normalizer of the geometric mixture below by `e^{-ε}` through Jensen's inequality under `ν_{s,z}` and the
forward KL; here the normalizer is bounded below by `3/4` through the Hellinger distance between the two endpoint posteriors (`geometric_partition_ge_three_quarters`), so the
factor is `4/3` instead of `e^ε`.  The Hellinger distance is obtained from the equal-time Jeffreys bound (`DirApproxV3KLVirtualReject`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Posterior

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {ι : Type*} [Fintype ι]

/-- A real symmetric matrix whose quadratic form `∑_{i,j} β_i β_j M_{ij}` is nonnegative at every
`β` is positive semidefinite. -/
theorem posSemidef_of_quadratic_nonneg (M : Matrix ι ι ℝ) (hsymm : ∀ i j, M i j = M j i)
    (h : ∀ β : EuclideanSpace ℝ ι, 0 ≤ ∑ i, ∑ j, (β i * β j) * M i j) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using (hsymm j i)
  · have hq := h (WithLp.toLp 2 x)
    refine le_of_le_of_eq hq ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show (x i * x j) * M i j = x i * (M i j * x j)
    ring

/-- The quadratic form of a weighted second-moment matrix is the weighted integral of the squared
projection. -/
theorem sum_quadratic_realWeightedSecondMoment (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hr : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) (β : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, (β i * β j) * realWeightedSecondMoment μ r U i j =
      ∫ x, r x * ⟪β, U x⟫ ^ 2 ∂μ := by
  have hpt : ∀ x : Ω, r x * ⟪β, U x⟫ ^ 2 = ∑ i, ∑ j, (β i * β j) * (r x * (U x i * U x j)) := by
    intro x
    rw [inner_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hr i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hr i j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

/-- Integrability of the weighted squared projection from the weighted coordinate products. -/
theorem integrable_weighted_inner_sq (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hr : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ) (β : EuclideanSpace ℝ ι) :
    Integrable (fun x => r x * ⟪β, U x⟫ ^ 2) μ := by
  have hi : Integrable
      (fun x => ∑ i, ∑ j, (β i * β j) * (r x * (U x i * U x j))) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hr i j).const_mul _
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  show (∑ i, ∑ j, (β i * β j) * (r x * (U x i * U x j))) = r x * ⟪β, U x⟫ ^ 2
  rw [inner_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Loewner monotonicity of weighted second moments.**  If `0 ≤ r ≤ s` almost everywhere, then
`∫ r U Uᵀ ⪯ ∫ s U Uᵀ`. -/
theorem realWeightedSecondMoment_loewner_mono_of_le (r s : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hrm : Measurable r)
    (hU : ∀ i, Measurable (fun x => U x i))
    (hs : ∀ i j, Integrable (fun x => s x * (U x i * U x j)) μ)
    (hle : ∀ᵐ x ∂μ, 0 ≤ r x ∧ r x ≤ s x) :
    Matrix.PosSemidef
      (fun i j => realWeightedSecondMoment μ s U i j - realWeightedSecondMoment μ r U i j) := by
  have hr : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ :=
    integrable_weighted_coordinate_product_of_le r s U hrm hU hle hs
  refine posSemidef_of_quadratic_nonneg _ (fun i j => ?_) (fun β => ?_)
  · have hsij : realWeightedSecondMoment μ s U i j = realWeightedSecondMoment μ s U j i := by
      simp only [realWeightedSecondMoment]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hrij : realWeightedSecondMoment μ r U i j = realWeightedSecondMoment μ r U j i := by
      simp only [realWeightedSecondMoment]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hsij, hrij]
  · have hsplit : ∑ i, ∑ j, (β i * β j) *
        (realWeightedSecondMoment μ s U i j - realWeightedSecondMoment μ r U i j) =
        (∑ i, ∑ j, (β i * β j) * realWeightedSecondMoment μ s U i j) -
          ∑ i, ∑ j, (β i * β j) * realWeightedSecondMoment μ r U i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, sum_quadratic_realWeightedSecondMoment r U hr β,
      sum_quadratic_realWeightedSecondMoment s U hs β, sub_nonneg]
    refine integral_mono_ae (integrable_weighted_inner_sq r U hr β)
      (integrable_weighted_inner_sq s U hs β) ?_
    filter_upwards [hle] with x hx
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

/-- **`lem:wide-to-narrow` (the measure-theoretic core).**  If `μ, ν` are equivalent probability laws with `squaredHellinger μ ν ≤ 1/16`, then the normalized
geometric interpolation `μ.tilted (θ llr ν μ)` has second moment matrix (of a fixed square-integrable `U`) of Frobenius norm at most
`(4/3) ((1-θ)|E_μ[U Uᵀ]|_F + θ |E_ν[U Uᵀ]|_F)`. -/
theorem sqrt_secondMoment_geometric_interpolation_le
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U)
    (hUμ : MemLp U 2 μ) (hUν : MemLp U 2 ν)
    (hH : squaredHellinger μ ν ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ.tilted (fun x => θ * llr ν μ x)) U)) ≤
      (4 / 3 : ℝ) * ((1 - θ) * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        θ * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := ν) U))) := by
  let w : Ω → ℝ := fun x => Real.exp (llr ν μ x)
  let d : Ω → ℝ := fun x => Real.exp (θ * llr ν μ x) /
    (∫ y, Real.exp (θ * llr ν μ y) ∂μ)
  let s : Ω → ℝ := fun x => (4 / 3 : ℝ) * ((1 - θ) + θ * w x)
  let ρ := positiveWeightMeasure μ d
  have hρeq : ρ = μ.tilted (fun x => θ * llr ν μ x) := rfl
  have hwm : Measurable w := (measurable_llr _ _).exp
  have hdm : Measurable d := by dsimp [d]; fun_prop
  have hUc (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  have hUsecondμ := integrable_real_coordinate_products U hUμ
  have hUsecondν := integrable_real_coordinate_products U hUν
  have hwsecond (i j : ι) : Integrable (fun x => w x * (U x i * U x j)) μ :=
    (integrable_exp_reverse_llr_smul_iff _ hμν hνμ).2 (hUsecondν i j)
  have hssecond (i j : ι) : Integrable (fun x => s x * (U x i * U x j)) μ := by
    have hi := (((hUsecondμ i j).const_mul (1 - θ)).add
      ((hwsecond i j).const_mul θ)).const_mul (4 / 3 : ℝ)
    convert hi using 1
    ext x
    dsimp [s]
    ring
  have hds : ∀ᵐ x ∂μ, 0 ≤ d x ∧ d x ≤ s x :=
    Filter.Eventually.of_forall (geometric_density_le_four_thirds_mixture hμν hνμ θ hθ hH)
  have hmono := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le d s U hdm hUc hssecond hds
  rw [realWeightedSecondMoment_eq_secondMomentMatrix d U hdm (hds.mono fun _ hx => hx.1)] at hmono
  have hwM : realWeightedSecondMoment μ w U = secondMomentMatrix (μ := ν) U := by
    rw [realWeightedSecondMoment_eq_secondMomentMatrix w U hwm
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
      show positiveWeightMeasure μ w = ν from positiveWeightMeasure_exp_reverse_llr_eq hμν hνμ]
  have hsM : realWeightedSecondMoment μ s U = fun i j => (4 / 3 : ℝ) *
      ((1 - θ) * secondMomentMatrix (μ := μ) U i j +
        θ * secondMomentMatrix (μ := ν) U i j) := by
    ext i j
    have heq (x : Ω) : s x * (U x i * U x j) = (4 / 3 : ℝ) *
      ((1 - θ) * (U x i * U x j) + θ * (w x * (U x i * U x j))) := by
      dsimp [s]; ring
    simp only [realWeightedSecondMoment, heq, integral_const_mul]
    rw [integral_add ((hUsecondμ i j).const_mul _) ((hwsecond i j).const_mul _),
      integral_const_mul, integral_const_mul]
    have hwMij := congrFun (congrFun hwM i) j
    exact congrArg (fun v => (4 / 3 : ℝ) * ((1 - θ) * secondMomentMatrix (μ := μ) U i j + θ * v)) hwMij
  have hsbound : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ s U)) ≤
      (4 / 3 : ℝ) * ((1 - θ) * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        θ * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := ν) U))) := by
    rw [hsM, sqrt_frobeniusSq_const_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    have hadd := sqrt_frobeniusSq_add_le
      (fun i j => (1 - θ) * secondMomentMatrix (μ := μ) U i j)
      (fun i j => θ * secondMomentMatrix (μ := ν) U i j)
    rw [sqrt_frobeniusSq_const_mul, sqrt_frobeniusSq_const_mul,
      abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1] at hadd
    exact mul_le_mul_of_nonneg_left hadd (by norm_num)
  rw [← hρeq]
  exact hmono.trans hsbound

/-- **`lem:wide-to-narrow`, Loewner form (the measure-theoretic core).**  If `μ, ν` are equivalent
probability laws with `squaredHellinger μ ν ≤ 1/16`, then the second moment matrix of a fixed
square-integrable `U` under the normalized geometric interpolation `μ.tilted (θ llr ν μ)` is
dominated in the Loewner order:
`E_{P_θ}[U Uᵀ] ⪯ (4/3) ((1-θ) E_μ[U Uᵀ] + θ E_ν[U Uᵀ])`.
This is the manuscript's positive semidefinite inequality, with the factor `4/3` in place of
`e^ε` (see the deviation note in the module docstring). -/
theorem secondMoment_geometric_interpolation_loewner
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U)
    (hUμ : MemLp U 2 μ) (hUν : MemLp U 2 ν)
    (hH : squaredHellinger μ ν ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.PosSemidef (fun i j =>
      (4 / 3 : ℝ) * ((1 - θ) * secondMomentMatrix (μ := μ) U i j +
          θ * secondMomentMatrix (μ := ν) U i j) -
        secondMomentMatrix (μ := μ.tilted (fun x => θ * llr ν μ x)) U i j) := by
  let w : Ω → ℝ := fun x => Real.exp (llr ν μ x)
  let d : Ω → ℝ := fun x => Real.exp (θ * llr ν μ x) /
    (∫ y, Real.exp (θ * llr ν μ y) ∂μ)
  let s : Ω → ℝ := fun x => (4 / 3 : ℝ) * ((1 - θ) + θ * w x)
  have hwm : Measurable w := (measurable_llr _ _).exp
  have hdm : Measurable d := by dsimp [d]; fun_prop
  have hUc (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  have hUsecondμ := integrable_real_coordinate_products U hUμ
  have hUsecondν := integrable_real_coordinate_products U hUν
  have hwsecond (i j : ι) : Integrable (fun x => w x * (U x i * U x j)) μ :=
    (integrable_exp_reverse_llr_smul_iff _ hμν hνμ).2 (hUsecondν i j)
  have hssecond (i j : ι) : Integrable (fun x => s x * (U x i * U x j)) μ := by
    have hi := (((hUsecondμ i j).const_mul (1 - θ)).add
      ((hwsecond i j).const_mul θ)).const_mul (4 / 3 : ℝ)
    convert hi using 1
    ext x
    dsimp [s]
    ring
  have hds : ∀ᵐ x ∂μ, 0 ≤ d x ∧ d x ≤ s x :=
    Filter.Eventually.of_forall (geometric_density_le_four_thirds_mixture hμν hνμ θ hθ hH)
  have hmono := realWeightedSecondMoment_loewner_mono_of_le d s U hdm hUc hssecond hds
  rw [realWeightedSecondMoment_eq_secondMomentMatrix d U hdm (hds.mono fun _ hx => hx.1)] at hmono
  have hwM : realWeightedSecondMoment μ w U = secondMomentMatrix (μ := ν) U := by
    rw [realWeightedSecondMoment_eq_secondMomentMatrix w U hwm
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
      show positiveWeightMeasure μ w = ν from positiveWeightMeasure_exp_reverse_llr_eq hμν hνμ]
  have hsM : realWeightedSecondMoment μ s U = fun i j => (4 / 3 : ℝ) *
      ((1 - θ) * secondMomentMatrix (μ := μ) U i j +
        θ * secondMomentMatrix (μ := ν) U i j) := by
    ext i j
    have heq (x : Ω) : s x * (U x i * U x j) = (4 / 3 : ℝ) *
      ((1 - θ) * (U x i * U x j) + θ * (w x * (U x i * U x j))) := by
      dsimp [s]; ring
    simp only [realWeightedSecondMoment, heq, integral_const_mul]
    rw [integral_add ((hUsecondμ i j).const_mul _) ((hwsecond i j).const_mul _),
      integral_const_mul, integral_const_mul]
    have hwMij := congrFun (congrFun hwM i) j
    exact congrArg (fun v => (4 / 3 : ℝ) * ((1 - θ) * secondMomentMatrix (μ := μ) U i j + θ * v)) hwMij
  rw [hsM] at hmono
  exact hmono

end Generic

section Posteriors

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`lem:wide-to-narrow` for the exact second moment `A*`** (`eq:virtual-second-moment`, `testedSecondMomentMatrix`): along the spatial chord `(1-θ) a + θ b` at the fixed
time `s + log v`, `v > 0`, if the posteriors at `a` and `b` have `squaredHellinger ≤ 1/16`, then
`|A*_{(1-θ)a+θb}|_F ≤ (4/3)((1-θ)|A*_a|_F + θ|A*_b|_F)`. -/
theorem sqrt_testedSecondMoment_chord_le (s v : ℝ) (hv : 0 < v) (z a b : EuclideanSpace ℝ ι)
    (hH : squaredHellinger (Channel.posterior prior (s + Real.log v) a)
      (Channel.posterior prior (s + Real.log v) b) ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z ((1 - θ) • a + θ • b))) ≤
      (4 / 3 : ℝ) * ((1 - θ) * Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z a)) +
        θ * Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s v z b))) := by
  have hm : Measurable (Tests.testedSignalOffset prior s z) := by
    unfold Tests.testedSignalOffset Tests.cachedSignal
    fun_prop
  have h := sqrt_secondMoment_geometric_interpolation_le
    (μ := Channel.posterior prior (s + Real.log v) a) (ν := Channel.posterior prior (s + Real.log v) b)
    (posterior_pair_absolutelyContinuous prior _ _ a b) (posterior_pair_absolutelyContinuous prior _ _ b a)
    (Tests.testedSignalOffset prior s z) hm (Tests.memLp_testedSignalOffset prior s v z a)
    (Tests.memLp_testedSignalOffset prior s v z b) hH θ hθ
  rw [posterior_geometric_interpolation_eq prior (s + Real.log v) θ a b] at h
  rw [Tests.testedSecondMomentMatrix_eq_secondMomentMatrix prior s v hv z,
    Tests.testedSecondMomentMatrix_eq_secondMomentMatrix prior s v hv z a,
    Tests.testedSecondMomentMatrix_eq_secondMomentMatrix prior s v hv z b]
  exact h

/-- **`lem:wide-to-narrow` for the exact second moment `A*`, Loewner form**
(`eq:virtual-second-moment`, `testedSecondMomentMatrix`): along the spatial chord `(1-θ) a + θ b`
at the fixed time `s + log v`, `v > 0`, if the posteriors at `a` and `b` have
`squaredHellinger ≤ 1/16`, then
`A*_{(1-θ)a+θb} ⪯ (4/3)((1-θ) A*_a + θ A*_b)`,
the manuscript's positive semidefinite inequality (with `4/3` in place of `e^ε`). -/
theorem testedSecondMoment_chord_loewner (s v : ℝ) (hv : 0 < v) (z a b : EuclideanSpace ℝ ι)
    (hH : squaredHellinger (Channel.posterior prior (s + Real.log v) a)
      (Channel.posterior prior (s + Real.log v) b) ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.PosSemidef
      ((4 / 3 : ℝ) • ((1 - θ) • Tests.testedSecondMomentMatrix prior s v z a +
          θ • Tests.testedSecondMomentMatrix prior s v z b) -
        Tests.testedSecondMomentMatrix prior s v z ((1 - θ) • a + θ • b)) := by
  have hm : Measurable (Tests.testedSignalOffset prior s z) := by
    unfold Tests.testedSignalOffset Tests.cachedSignal
    fun_prop
  have h := secondMoment_geometric_interpolation_loewner
    (μ := Channel.posterior prior (s + Real.log v) a) (ν := Channel.posterior prior (s + Real.log v) b)
    (posterior_pair_absolutelyContinuous prior _ _ a b) (posterior_pair_absolutelyContinuous prior _ _ b a)
    (Tests.testedSignalOffset prior s z) hm (Tests.memLp_testedSignalOffset prior s v z a)
    (Tests.memLp_testedSignalOffset prior s v z b) hH θ hθ
  rw [posterior_geometric_interpolation_eq prior (s + Real.log v) θ a b] at h
  have key : ∀ x : EuclideanSpace ℝ ι, Tests.testedSecondMomentMatrix prior s v z x =
      (Matrix.of (Posterior.secondMomentMatrix (μ := Channel.posterior prior (s + Real.log v) x)
        (Tests.testedSignalOffset prior s z)) : Matrix ι ι ℝ) :=
    fun x => Tests.testedSecondMomentMatrix_eq_secondMomentMatrix prior s v hv z x
  have hEq : ((4 / 3 : ℝ) • ((1 - θ) • Tests.testedSecondMomentMatrix prior s v z a +
        θ • Tests.testedSecondMomentMatrix prior s v z b) -
      Tests.testedSecondMomentMatrix prior s v z ((1 - θ) • a + θ • b)) =
      (fun i j => (4 / 3 : ℝ) * ((1 - θ) * Posterior.secondMomentMatrix
            (μ := Channel.posterior prior (s + Real.log v) a)
            (Tests.testedSignalOffset prior s z) i j +
          θ * Posterior.secondMomentMatrix
            (μ := Channel.posterior prior (s + Real.log v) b)
            (Tests.testedSignalOffset prior s z) i j) -
        Posterior.secondMomentMatrix
          (μ := Channel.posterior prior (s + Real.log v) ((1 - θ) • a + θ • b))
          (Tests.testedSignalOffset prior s z) i j) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      key a, key b, key ((1 - θ) • a + θ • b), Matrix.of_apply]
  rw [hEq]
  exact h

end Posteriors

end SqrtDiffusion.Posterior

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Posterior

section Chord

variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The ratio `θ_r = (ρ_J/ρ_*)^r` of `lem:wide-to-narrow` lies in `[0,1]` when `ρ_J ≤ ρ_*`. -/
theorem rhoRatio_mem_Icc {ρJ ρS : ℝ} (hJ1 : 1 ≤ ρJ) (hle : ρJ ≤ ρS) (r : ℕ) :
    (ρJ / ρS) ^ r ∈ Set.Icc (0 : ℝ) 1 := by
  have hS : 0 < ρS := lt_of_lt_of_le one_pos (hJ1.trans hle)
  refine ⟨by positivity, pow_le_one₀ (by positivity) ?_⟩
  rw [div_le_one hS]
  exact hle

/-- **`lem:wide-to-narrow`, first assertion.**  The auxiliary point of the exact construction formed with `ρ_J` is the point of the chord from the Euler look-ahead
point `Z^E(u₊)` to the corresponding point formed with `ρ_*`, with parameter `θ_r = (ρ_J/ρ_*)^r`: the iterates and Chebyshev coefficients do not depend on `ρ`. -/
theorem rhoJ_aux_eq_chord (cJ cS : ℝ) [RhoJ.RhoJOK J cJ] [RhoStar.RhoStarOK J cS] (hJ : 2 ≤ J)
    (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (k : Fin J × Posterior.HullIndex J)
    (hle : Predictor.rhoJ cJ J ≤ Predictor.rhoJ cS J) :
    RhoJ.coarsePotentialPoint cJ hJ prior s h Cstar z k =
      (1 - (Predictor.rhoJ cJ J / Predictor.rhoJ cS J) ^ k.2.1.2.val) • coarseTrajectoryEuler prior s h z +
        (Predictor.rhoJ cJ J / Predictor.rhoJ cS J) ^ k.2.1.2.val •
          RhoStar.coarsePotentialPoint cS hJ prior s h Cstar z k := by
  have hJ1 : 0 < Predictor.rhoJ cS J := by
    have := RhoStar.rhoJ_pos cS J
    exact this
  rw [RhoJ.coarsePotentialPoint_eq_euler_coefficient, RhoStar.coarsePotentialPoint_eq_euler_coefficient,
    coarseTrajectoryEuler_eq_eulerMap]
  have key : (Predictor.rhoJ cJ J / Predictor.rhoJ cS J) ^ k.2.1.2.val * (Predictor.rhoJ cS J) ^ k.2.1.2.val =
      (Predictor.rhoJ cJ J) ^ k.2.1.2.val := by
    rw [div_pow]
    field_simp
  change _ = (1 - _) • _ + _ • (_ + (Posterior.hullAuxSign k.2.2 * (Cstar * h * (J : ℝ) ^ 2 * (Predictor.rhoJ cS J) ^ k.2.1.2.val)) • _)
  change _ + (Posterior.hullAuxSign k.2.2 * (Cstar * h * (J : ℝ) ^ 2 * (Predictor.rhoJ cJ J) ^ k.2.1.2.val)) • _ = _
  rw [← key]
  module

end Chord

end SqrtDiffusion.Algorithm.DirectApprox
