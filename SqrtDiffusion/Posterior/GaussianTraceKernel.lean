import SqrtDiffusion.Posterior.GaussianKernel

/-!
# Polynomial Gaussian exponential moments

Actual first and second Gaussian exponential moments for the direct trace
kernel proof. These are integration identities, not assumed Stein bounds.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Posterior

/-- Coordinate-free polynomial likelihood with tilt strength `t²`. -/
def gaussianTraceExponential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (g u : E) : ℝ :=
  (⟪u, g⟫ / t - ‖u‖ ^ 2) * gaussianExponential t g u

theorem integral_mul_exp_gaussianReal (t : ℝ) :
    ∫ x : ℝ, x * Real.exp (t * x) ∂gaussianReal 0 1 =
      t * Real.exp (t ^ 2 / 2) := by
  have hmgf := hasDerivAt_mgf (X := id) (μ := gaussianReal 0 1) (t := t) (by simp)
  rw [mgf_id_gaussianReal] at hmgf
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
  have he := (((hasDerivAt_id t).pow 2).div_const 2).exp
  dsimp only [id_eq, Pi.pow_apply] at he
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    convert he using 1
    ring
  exact hmgf.unique hexp

theorem integral_sq_mul_exp_gaussianReal (t : ℝ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (t * x) ∂gaussianReal 0 1 =
      (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  have hmoment := hasDerivAt_integral_pow_mul_exp_real
    (X := id) (μ := gaussianReal 0 1) (t := t) (by simp) 1
  simp only [pow_one, Nat.reduceAdd, id_eq] at hmoment
  have heq : (fun s : ℝ => ∫ x : ℝ, x * Real.exp (s * x) ∂gaussianReal 0 1) =
      fun s => s * Real.exp (s ^ 2 / 2) := by
    funext s
    exact integral_mul_exp_gaussianReal s
  rw [heq] at hmoment
  have he := (((hasDerivAt_id t).pow 2).div_const 2).exp
  have hproduct := (hasDerivAt_id t).mul he
  dsimp only [id_eq, Pi.pow_apply, Pi.mul_apply] at hproduct
  have hexp : HasDerivAt (fun s : ℝ => s * Real.exp (s ^ 2 / 2))
      ((1 + t ^ 2) * Real.exp (t ^ 2 / 2)) t := by
    convert hproduct using 1
    · rfl
    · ring
  exact hmoment.unique hexp

/-- One-dimensional normalized Gaussian likelihood. -/
def gaussianScalarExponential (t x : ℝ) : ℝ := Real.exp (t * x - t ^ 2 / 2)

theorem integral_gaussianScalarExponential (t : ℝ) :
    ∫ x, gaussianScalarExponential t x ∂gaussianReal 0 1 = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  simp only [gaussianScalarExponential, Real.exp_sub, integral_div, h,
    div_self (Real.exp_ne_zero _)]

theorem integral_mul_gaussianScalarExponential (t : ℝ) :
    ∫ x, x * gaussianScalarExponential t x ∂gaussianReal 0 1 = t := by
  simp only [gaussianScalarExponential, Real.exp_sub, ← mul_div_assoc, integral_div,
    integral_mul_exp_gaussianReal, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

theorem integral_sq_mul_gaussianScalarExponential (t : ℝ) :
    ∫ x, x ^ 2 * gaussianScalarExponential t x ∂gaussianReal 0 1 = 1 + t ^ 2 := by
  simp only [gaussianScalarExponential, Real.exp_sub, ← mul_div_assoc, integral_div,
    integral_sq_mul_exp_gaussianReal, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

theorem integrable_pow_mul_gaussianScalarExponential (t : ℝ) (n : ℕ) :
    Integrable (fun x => x ^ n * gaussianScalarExponential t x) (gaussianReal 0 1) := by
  have hi := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := id) (μ := gaussianReal 0 1) (v := t) (by simp) n
  simpa only [gaussianScalarExponential, Real.exp_sub, ← mul_div_assoc, id_eq] using
    hi.div_const (Real.exp (t ^ 2 / 2))

section ProductMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual independent standard Gaussian coordinates. -/
def gaussianPi : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- Product form of the normalized Gaussian exponential. -/
def gaussianPiExponential (q g : ι → ℝ) : ℝ :=
  ∏ i, gaussianScalarExponential (q i) (g i)

omit [DecidableEq ι] in
/-- Finite monomials have integrable Gaussian exponential weights. -/
theorem integrable_gaussianPiMonomial (q : ι → ℝ) (n : ι → ℕ) :
    Integrable (fun g => (∏ i, (g i) ^ n i) * gaussianPiExponential q g) gaussianPi := by
  simp only [gaussianPiExponential, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod fun i => integrable_pow_mul_gaussianScalarExponential (q i) (n i)

omit [DecidableEq ι] in
/-- Gaussian monomial integration factors into actual one-dimensional integrals. -/
theorem integral_gaussianPiMonomial (q : ι → ℝ) (n : ι → ℕ) :
    ∫ g, (∏ i, (g i) ^ n i) * gaussianPiExponential q g ∂gaussianPi =
      ∏ i, ∫ x, x ^ n i * gaussianScalarExponential (q i) x ∂gaussianReal 0 1 := by
  simp only [gaussianPiExponential, ← Finset.prod_mul_distrib, gaussianPi]
  exact integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 1)
    (fun i x => x ^ n i * gaussianScalarExponential (q i) x)

omit [DecidableEq ι] in
theorem integral_gaussianPiExponential (q : ι → ℝ) :
    ∫ g, gaussianPiExponential q g ∂gaussianPi = 1 := by
  have h := integral_gaussianPiMonomial q (fun _ => 0)
  simpa only [pow_zero, Finset.prod_const_one, one_mul,
    integral_gaussianScalarExponential] using h

theorem prod_coordinatePow (g : ι → ℝ) (i : ι) (n : ℕ) :
    (∏ k, (g k) ^ (if k = i then n else 0)) = (g i) ^ n := by
  have heq (k : ι) : (g k) ^ (if k = i then n else 0) =
      if k = i then (g k) ^ n else 1 := by
    split_ifs <;> simp
  simp_rw [heq]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem integrable_gaussianPiCoordinatePow (q : ι → ℝ) (i : ι) (n : ℕ) :
    Integrable (fun g => (g i) ^ n * gaussianPiExponential q g) gaussianPi := by
  simpa only [prod_coordinatePow] using
    integrable_gaussianPiMonomial q (fun k => if k = i then n else 0)

theorem integral_gaussianPiCoordinatePow (q : ι → ℝ) (i : ι) (n : ℕ) :
    ∫ g, (g i) ^ n * gaussianPiExponential q g ∂gaussianPi =
      ∫ x, x ^ n * gaussianScalarExponential (q i) x ∂gaussianReal 0 1 := by
  have h := integral_gaussianPiMonomial q (fun k => if k = i then n else 0)
  have hfactor (k : ι) :
      (∫ x, x ^ (if k = i then n else 0) * gaussianScalarExponential (q k) x
        ∂gaussianReal 0 1) =
      if k = i then ∫ x, x ^ n * gaussianScalarExponential (q k) x ∂gaussianReal 0 1
      else 1 := by
    split_ifs with hk
    · rfl
    · simp only [pow_zero, one_mul, integral_gaussianScalarExponential]
  simp only [prod_coordinatePow] at h
  simp_rw [hfactor] at h
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h

theorem integral_gaussianPiCoordinate (q : ι → ℝ) (i : ι) :
    ∫ g, g i * gaussianPiExponential q g ∂gaussianPi = q i := by
  simpa only [pow_one, integral_mul_gaussianScalarExponential] using
    integral_gaussianPiCoordinatePow q i 1

theorem integral_gaussianPiCoordinateSq (q : ι → ℝ) (i : ι) :
    ∫ g, (g i) ^ 2 * gaussianPiExponential q g ∂gaussianPi = 1 + (q i) ^ 2 := by
  simpa only [integral_sq_mul_gaussianScalarExponential] using
    integral_gaussianPiCoordinatePow q i 2

theorem integrable_gaussianPiCoordinateMul (q : ι → ℝ) (i j : ι) :
    Integrable (fun g => (g i * g j) * gaussianPiExponential q g) gaussianPi := by
  simpa only [pow_add, Finset.prod_mul_distrib, prod_coordinatePow, pow_one] using
    integrable_gaussianPiMonomial q (fun k => (if k = i then 1 else 0) +
      (if k = j then 1 else 0))

/-- Mixed coordinate second moments retain the exact Kronecker covariance. -/
theorem integral_gaussianPiCoordinateMul (q : ι → ℝ) (i j : ι) :
    ∫ g, (g i * g j) * gaussianPiExponential q g ∂gaussianPi =
      q i * q j + if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simpa only [pow_two, ite_true, add_comm] using integral_gaussianPiCoordinateSq q i
  · have h := integral_gaussianPiMonomial q (fun k => (if k = i then 1 else 0) +
      (if k = j then 1 else 0))
    have hfactor (k : ι) :
        (∫ x, x ^ ((if k = i then 1 else 0) + (if k = j then 1 else 0)) *
          gaussianScalarExponential (q k) x ∂gaussianReal 0 1) =
        (if k = i then q k else 1) * (if k = j then q k else 1) := by
      by_cases hki : k = i
      · subst k
        simp only [hij, ite_true, ite_false, Nat.add_zero, pow_one,
          integral_mul_gaussianScalarExponential, mul_one]
      · by_cases hkj : k = j
        · subst k
          simp only [Ne.symm hij, ite_true, ite_false, Nat.zero_add, pow_one,
            integral_mul_gaussianScalarExponential, one_mul]
        · simp only [hki, hkj, ite_false, Nat.add_zero, pow_zero, one_mul,
            integral_gaussianScalarExponential]
    simp_rw [hfactor] at h
    simpa only [pow_add, Finset.prod_mul_distrib, prod_coordinatePow, pow_one,
      Finset.prod_ite_eq', Finset.mem_univ,
      ite_true, hij, ite_false, add_zero] using h

theorem integral_gaussianPiLinear (q a : ι → ℝ) :
    ∫ g, dotProduct a g * gaussianPiExponential q g ∂gaussianPi = dotProduct a q := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_gaussianPiCoordinate]
  · intro i _
    have hi := integrable_gaussianPiCoordinatePow q i 1
    simp only [pow_one] at hi
    exact hi.const_mul (a i)

omit [DecidableEq ι] in
theorem integrable_gaussianPiExponential (q : ι → ℝ) :
    Integrable (gaussianPiExponential q) gaussianPi := by
  simpa only [pow_zero, Finset.prod_const_one, one_mul] using
    integrable_gaussianPiMonomial q (fun _ => 0)

theorem integrable_gaussianPiLinear (q a : ι → ℝ) :
    Integrable (fun g => dotProduct a g * gaussianPiExponential q g) gaussianPi := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]
  apply integrable_finsetSum
  intro i _
  have hi := integrable_gaussianPiCoordinatePow q i 1
  simp only [pow_one] at hi
  exact hi.const_mul (a i)

theorem integrable_gaussianPiLinearMul (q a b : ι → ℝ) :
    Integrable (fun g => (dotProduct a g * dotProduct b g) * gaussianPiExponential q g)
      gaussianPi := by
  have hexpand (g : ι → ℝ) :
      (dotProduct a g * dotProduct b g) * gaussianPiExponential q g =
      ∑ i, ∑ j, (a i * b j) * ((g i * g j) * gaussianPiExponential q g) := by
    unfold dotProduct
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexpand]
  apply integrable_finsetSum
  intro i _
  exact integrable_finsetSum _ fun j _ =>
    (integrable_gaussianPiCoordinateMul q i j).const_mul _

theorem integral_gaussianPiLinearMul (q a b : ι → ℝ) :
    ∫ g, (dotProduct a g * dotProduct b g) * gaussianPiExponential q g ∂gaussianPi =
      dotProduct a b + dotProduct a q * dotProduct b q := by
  have hexpand (g : ι → ℝ) :
      (dotProduct a g * dotProduct b g) * gaussianPiExponential q g =
      ∑ i, ∑ j, (a i * b j) * ((g i * g j) * gaussianPiExponential q g) := by
    unfold dotProduct
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun j _ =>
        (integrable_gaussianPiCoordinateMul q _ j).const_mul _)]
    simp only [integral_const_mul, integral_gaussianPiCoordinateMul]
    have hsum : (∑ i, ∑ j, (a i * b j) * (q i * q j + if i = j then 1 else 0)) =
        (∑ i, ∑ j, (a i * q i) * (b j * q j)) +
          (∑ i, ∑ j, if i = j then a i * b j else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [hsum]
    simp only [← Finset.sum_mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, dotProduct]
    ring
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      (integrable_gaussianPiCoordinateMul q i j).const_mul _

/-- Affine mixed moments under a normalized Gaussian exponential. -/
theorem integral_gaussianPiAffineLinearMul (q a b : ι → ℝ) (A B : ℝ) :
    ∫ g, ((dotProduct a g - A) * (dotProduct b g - B)) * gaussianPiExponential q g
      ∂gaussianPi = dotProduct a b + (dotProduct a q - A) * (dotProduct b q - B) := by
  have hexpand (g : ι → ℝ) :
      ((dotProduct a g - A) * (dotProduct b g - B)) * gaussianPiExponential q g =
      ((dotProduct a g * dotProduct b g) * gaussianPiExponential q g -
        B * (dotProduct a g * gaussianPiExponential q g)) -
        (A * (dotProduct b g * gaussianPiExponential q g) -
        (A * B) * gaussianPiExponential q g) := by ring
  simp_rw [hexpand]
  rw [integral_sub
      (f := fun g => (dotProduct a g * dotProduct b g) * gaussianPiExponential q g -
        B * (dotProduct a g * gaussianPiExponential q g))
      (g := fun g => A * (dotProduct b g * gaussianPiExponential q g) -
        (A * B) * gaussianPiExponential q g)
      ((integrable_gaussianPiLinearMul q a b).sub
        ((integrable_gaussianPiLinear q a).const_mul B))
      (((integrable_gaussianPiLinear q b).const_mul A).sub
        ((integrable_gaussianPiExponential q).const_mul (A * B))),
    integral_sub (integrable_gaussianPiLinearMul q a b)
      ((integrable_gaussianPiLinear q a).const_mul B),
    integral_sub ((integrable_gaussianPiLinear q b).const_mul A)
      ((integrable_gaussianPiExponential q).const_mul (A * B))]
  simp only [integral_const_mul, integral_gaussianPiLinearMul,
    integral_gaussianPiLinear, integral_gaussianPiExponential]
  ring

omit [DecidableEq ι] in
theorem gaussianPiExponential_eq_exp (q g : ι → ℝ) :
    gaussianPiExponential q g = Real.exp (dotProduct q g - dotProduct q q / 2) := by
  simp only [gaussianPiExponential, gaussianScalarExponential, ← Real.exp_sum, dotProduct]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_div]
  simp only [pow_two]

omit [DecidableEq ι] in
/-- Product Gaussian likelihood cancellation, in finite-coordinate form. -/
theorem gaussianPiExponential_mul (q r g : ι → ℝ) :
    gaussianPiExponential q g * gaussianPiExponential r g =
      gaussianPiExponential (q + r) g * Real.exp (dotProduct q r) := by
  simp only [gaussianPiExponential_eq_exp, ← Real.exp_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_comm r q]
  congr 1
  ring

/-- Polynomial likelihood used in the direct trace estimate; `t²` is the tilt strength. -/
def gaussianPiTrace (t : ℝ) (g u : ι → ℝ) : ℝ :=
  (dotProduct u g / t - dotProduct u u) * gaussianPiExponential (t • u) g

/-- Exact trace replica kernel, with actual independent standard Gaussian coordinates. -/
theorem integral_gaussianPiTrace_mul (t : ℝ) (ht : t ≠ 0) (u v : ι → ℝ) :
    ∫ g, gaussianPiTrace t g u * gaussianPiTrace t g v ∂gaussianPi =
      Real.exp (t ^ 2 * dotProduct u v) *
        (dotProduct u v / t ^ 2 + (dotProduct u v) ^ 2) := by
  have hexpand (g : ι → ℝ) : gaussianPiTrace t g u * gaussianPiTrace t g v =
      Real.exp (dotProduct (t • u) (t • v)) *
      (((dotProduct (t⁻¹ • u) g - dotProduct u u) *
        (dotProduct (t⁻¹ • v) g - dotProduct v v)) *
        gaussianPiExponential (t • u + t • v) g) := by
    calc
      gaussianPiTrace t g u * gaussianPiTrace t g v =
          ((dotProduct u g / t - dotProduct u u) *
          (dotProduct v g / t - dotProduct v v)) *
          (gaussianPiExponential (t • u) g * gaussianPiExponential (t • v) g) := by
        unfold gaussianPiTrace
        ring
      _ = _ := by
        rw [gaussianPiExponential_mul]
        simp only [smul_dotProduct, smul_eq_mul, div_eq_mul_inv]
        ring
  simp_rw [hexpand]
  rw [integral_const_mul, integral_gaussianPiAffineLinearMul]
  have hexponent : dotProduct (t • u) (t • v) = t ^ 2 * dotProduct u v := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hexponent]
  congr 1
  simp only [smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [dotProduct_comm v u]
  field_simp
  ring

omit [DecidableEq ι] in
/-- Rotation splits an exponential likelihood into two independent Gaussian factors. -/
theorem gaussianPiExponential_rotation (t ρ σ : ℝ) (hrotation : ρ ^ 2 + σ ^ 2 = 1)
    (g h u : ι → ℝ) :
    gaussianPiExponential (t • u) (ρ • g + σ • h) =
      gaussianPiExponential ((t * ρ) • u) g * gaussianPiExponential ((t * σ) • u) h := by
  simp only [gaussianPiExponential_eq_exp, ← Real.exp_add, smul_dotProduct,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  congr 1
  have hnorm := congrArg (fun r : ℝ => t ^ 2 * dotProduct u u * r / 2) hrotation
  nlinarith [hnorm]

/-- The polynomial trace likelihood has Mehler factor `ρ²`. -/
theorem integral_gaussianPiTrace_mehler (t ρ σ : ℝ) (ht : t ≠ 0) (hρ : ρ ≠ 0)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g u : ι → ℝ) :
    ∫ h, gaussianPiTrace t (ρ • g + σ • h) u ∂gaussianPi =
      ρ ^ 2 * gaussianPiTrace (t * ρ) g u := by
  have hexpand (h : ι → ℝ) : gaussianPiTrace t (ρ • g + σ • h) u =
      gaussianPiExponential ((t * ρ) • u) g *
      (((σ / t) * dotProduct u h + (ρ / t * dotProduct u g - dotProduct u u)) *
        gaussianPiExponential ((t * σ) • u) h) := by
    unfold gaussianPiTrace
    rw [gaussianPiExponential_rotation t ρ σ hrotation]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  have hinner (q : ι → ℝ) (C D : ℝ) :
      ∫ h, (C * dotProduct u h + D) * gaussianPiExponential q h ∂gaussianPi =
        C * dotProduct u q + D := by
    have hsplit (h : ι → ℝ) : (C * dotProduct u h + D) * gaussianPiExponential q h =
        C * (dotProduct u h * gaussianPiExponential q h) + D * gaussianPiExponential q h := by
      ring
    simp_rw [hsplit]
    rw [integral_add ((integrable_gaussianPiLinear q u).const_mul C)
      ((integrable_gaussianPiExponential q).const_mul D)]
    simp only [integral_const_mul, integral_gaussianPiLinear,
      integral_gaussianPiExponential, mul_one]
  simp_rw [hexpand]
  rw [integral_const_mul, hinner]
  unfold gaussianPiTrace
  simp only [dotProduct_smul, smul_eq_mul]
  have hσ : σ ^ 2 = 1 - ρ ^ 2 := by linarith
  have hscalar : σ / t * (t * σ * dotProduct u u) +
      (ρ / t * dotProduct u g - dotProduct u u) =
      ρ ^ 2 * (dotProduct u g / (t * ρ) - dotProduct u u) := by
    field_simp
    rw [hσ]
    ring
  rw [hscalar]
  ring

omit [DecidableEq ι] in
theorem gaussianExponential_toLp (t : ℝ) (g u : ι → ℝ) :
    gaussianExponential t (WithLp.toLp 2 g) (WithLp.toLp 2 u) =
      gaussianPiExponential (t • u) g := by
  rw [gaussianPiExponential_eq_exp]
  unfold gaussianExponential
  rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.real_norm_sq_eq]
  simp only [star_trivial]
  rw [dotProduct_comm g u]
  have hnorm : (∑ i, (u i) ^ 2) = dotProduct u u := by
    simp only [dotProduct, pow_two]
  rw [hnorm]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

omit [DecidableEq ι] in
theorem gaussianTraceExponential_toLp (t : ℝ) (g u : ι → ℝ) :
    gaussianTraceExponential t (WithLp.toLp 2 g) (WithLp.toLp 2 u) =
      gaussianPiTrace t g u := by
  unfold gaussianTraceExponential gaussianPiTrace
  rw [gaussianExponential_toLp, EuclideanSpace.inner_toLp_toLp,
    EuclideanSpace.real_norm_sq_eq]
  simp only [star_trivial]
  rw [dotProduct_comm g u]
  simp only [dotProduct, pow_two]

/-- The coordinate trace kernel is an identity under actual Mathlib `stdGaussian`. -/
theorem integral_gaussianTraceExponential_mul_toLp (t : ℝ) (ht : t ≠ 0) (u v : ι → ℝ) :
    ∫ g : EuclideanSpace ℝ ι,
      gaussianTraceExponential t g (WithLp.toLp 2 u) *
        gaussianTraceExponential t g (WithLp.toLp 2 v) ∂stdGaussian (EuclideanSpace ℝ ι) =
      Real.exp (t ^ 2 * dotProduct u v) *
        (dotProduct u v / t ^ 2 + (dotProduct u v) ^ 2) := by
  rw [← map_pi_eq_stdGaussian (ι := ι), integral_map]
  · simp only [gaussianTraceExponential_toLp]
    exact integral_gaussianPiTrace_mul t ht u v
  · fun_prop
  · unfold gaussianTraceExponential gaussianExponential
    fun_prop

theorem integral_gaussianTraceExponential_mul_euclidean (t : ℝ) (ht : t ≠ 0)
    (u v : EuclideanSpace ℝ ι) :
    ∫ g, gaussianTraceExponential t g u * gaussianTraceExponential t g v
      ∂stdGaussian (EuclideanSpace ℝ ι) =
      Real.exp (t ^ 2 * ⟪u, v⟫) * (⟪u, v⟫ / t ^ 2 + ⟪u, v⟫ ^ 2) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp u)]
  simpa only [WithLp.toLp_ofLp] using
    integral_gaussianTraceExponential_mul_toLp t ht (WithLp.ofLp u) (WithLp.ofLp v)

theorem integral_gaussianTraceExponential_mehler_toLp (t ρ σ : ℝ)
    (ht : t ≠ 0) (hρ : ρ ≠ 0) (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g u : ι → ℝ) :
    ∫ h : EuclideanSpace ℝ ι,
      gaussianTraceExponential t (ρ • WithLp.toLp 2 g + σ • h) (WithLp.toLp 2 u)
      ∂stdGaussian (EuclideanSpace ℝ ι) =
      ρ ^ 2 * gaussianTraceExponential (t * ρ) (WithLp.toLp 2 g) (WithLp.toLp 2 u) := by
  rw [← map_pi_eq_stdGaussian (ι := ι), integral_map]
  · change (∫ h, gaussianTraceExponential t (WithLp.toLp 2 (ρ • g + σ • h))
      (WithLp.toLp 2 u) ∂gaussianPi) = _
    simp only [gaussianTraceExponential_toLp]
    exact integral_gaussianPiTrace_mehler t ρ σ ht hρ hrotation g u
  · fun_prop
  · unfold gaussianTraceExponential gaussianExponential
    fun_prop

theorem integral_gaussianTraceExponential_mehler_euclidean (t ρ σ : ℝ)
    (ht : t ≠ 0) (hρ : ρ ≠ 0) (hrotation : ρ ^ 2 + σ ^ 2 = 1)
    (g u : EuclideanSpace ℝ ι) :
    ∫ h, gaussianTraceExponential t (ρ • g + σ • h) u ∂stdGaussian (EuclideanSpace ℝ ι) =
      ρ ^ 2 * gaussianTraceExponential (t * ρ) g u := by
  simpa only [WithLp.toLp_ofLp] using
    integral_gaussianTraceExponential_mehler_toLp t ρ σ ht hρ hrotation
      (WithLp.ofLp g) (WithLp.ofLp u)

end ProductMoments

section CoordinateFreeTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Basis-independent trace replica kernel; its constants do not depend on dimension. -/
theorem integral_gaussianTraceExponential_mul (t : ℝ) (ht : t ≠ 0) (u v : E) :
    ∫ g, gaussianTraceExponential t g u * gaussianTraceExponential t g v ∂stdGaussian E =
      Real.exp (t ^ 2 * ⟪u, v⟫) * (⟪u, v⟫ / t ^ 2 + ⟪u, v⟫ ^ 2) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have h := integral_gaussianTraceExponential_mul_euclidean t ht (e u) (e v)
  rw [← stdGaussian_map e, integral_map] at h
  · simpa only [gaussianTraceExponential, gaussianExponential, e.inner_map_map,
      e.norm_map] using h
  · fun_prop
  · unfold gaussianTraceExponential gaussianExponential
    fun_prop

/-- Basis-independent Mehler action of the polynomial trace likelihood. -/
theorem integral_gaussianTraceExponential_mehler (t ρ σ : ℝ)
    (ht : t ≠ 0) (hρ : ρ ≠ 0) (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g u : E) :
    ∫ h, gaussianTraceExponential t (ρ • g + σ • h) u ∂stdGaussian E =
      ρ ^ 2 * gaussianTraceExponential (t * ρ) g u := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have h := integral_gaussianTraceExponential_mehler_euclidean t ρ σ ht hρ hrotation
    (e g) (e u)
  rw [← stdGaussian_map e, integral_map] at h
  · simpa only [gaussianTraceExponential, gaussianExponential, ← e.map_smul,
      ← e.map_add, e.inner_map_map, e.norm_map] using h
  · fun_prop
  · unfold gaussianTraceExponential gaussianExponential
    fun_prop

end CoordinateFreeTrace

end SqrtDiffusion.Posterior
