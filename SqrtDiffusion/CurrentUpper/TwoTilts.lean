import SqrtDiffusion.Predictor.NovemberTwoTiltVector

/-! Operator-norm control for the positive pair moment in current
`lem:twotilts`. No sector or displacement smallness is imposed. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory SqrtDiffusion.Posterior
open scoped BigOperators RealInnerProductSpace ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι]

/-- The actual real weighted second-moment matrix, as a Euclidean operator.
Its norm is the source's operator norm, rather than its Frobenius norm. -/
def weightedSecondMomentOperator (μ : Measure Ω) (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := by
  classical
  exact (Matrix.toEuclideanLin (realWeightedSecondMoment μ r U)).toContinuousLinearMap

/-- Every real direction is controlled by the operator norm of its actual
weighted matrix. This estimate is independent of any tilt hypotheses. -/
theorem integral_weighted_projection_sq_le_operator (μ : Measure Ω)
    (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι) (β : EuclideanSpace ℝ ι)
    (hsecond : ∀ i j, Integrable (fun x => r x*(U x i*U x j)) μ) :
    (∫ x, r x*⟪β,U x⟫^2 ∂μ) ≤ ‖weightedSecondMomentOperator μ r U‖*‖β‖^2 := by
  classical
  have he : (∫ x, r x*⟪β,U x⟫^2 ∂μ) =
      ⟪β,weightedSecondMomentOperator μ r U β⟫ := by
    rw [integral_weighted_projection_sq r U β hsecond]
    have hact : weightedSecondMomentOperator μ r U β =
        WithLp.toLp 2 (fun i => ∑ j, realWeightedSecondMoment μ r U i j * β j) := rfl
    rw [hact, EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, ∑ j, (β i*β j)*realWeightedSecondMoment μ r U i j) =
      ∑ i, (∑ j, realWeightedSecondMoment μ r U i j*β j)*β i
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  calc
    _ ≤ ‖β‖*‖weightedSecondMomentOperator μ r U β‖ := real_inner_le_norm _ _
    _ ≤ ‖β‖*(‖weightedSecondMomentOperator μ r U‖*‖β‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- A real symmetric pair matrix controls a complex test vector without
replacing its operator norm by a larger Frobenius bound. -/
theorem integral_weighted_complex_projection_sq_le_operator (μ : Measure Ω)
    (r : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι) (ζ : ι → ℂ)
    (hsecond : ∀ i j, Integrable (fun x => r x*(U x i*U x j)) μ) :
    (∫ x, r x*‖complexCoordinatePairing ζ (U x)‖^2 ∂μ) ≤
      ‖weightedSecondMomentOperator μ r U‖ * ∑ i, ‖ζ i‖^2 := by
  simp_rw [complexCoordinatePairing_norm_sq, mul_add]
  rw [integral_add (integrable_weighted_projection_sq r U _ hsecond)
    (integrable_weighted_projection_sq r U _ hsecond), complex_coordinate_norm_sq_re_im, mul_add]
  exact add_le_add (integral_weighted_projection_sq_le_operator μ r U _ hsecond)
    (integral_weighted_projection_sq_le_operator μ r U _ hsecond)

/-- Weighted Cauchy--Schwarz for two complex scalar projections, retaining
genuine product integrability as well as the sharp square-root bound. -/
theorem weighted_complex_projection_product (μ : Measure Ω) (r : Ω → ℝ)
    (f g : Ω → ℂ) (hrm : Measurable r) (hfm : Measurable f) (hgm : Measurable g)
    (hr : ∀ x, 0 ≤ r x)
    (hf : Integrable (fun x => r x*‖f x‖^2) μ)
    (hg : Integrable (fun x => r x*‖g x‖^2) μ) :
    Integrable (fun x => r x*‖f x‖*‖g x‖) μ ∧
    (∫ x, r x*‖f x‖*‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, r x*‖f x‖^2 ∂μ)*Real.sqrt (∫ x, r x*‖g x‖^2 ∂μ) := by
  let F := fun x => Real.sqrt (r x)*‖f x‖
  let G := fun x => Real.sqrt (r x)*‖g x‖
  have hF : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq (hrm.sqrt.mul hfm.norm).aestronglyMeasurable).2
    simpa only [F, Pi.mul_apply, mul_pow, Real.sq_sqrt (hr _)] using hf
  have hG : MemLp G 2 μ := by
    apply (memLp_two_iff_integrable_sq (hrm.sqrt.mul hgm.norm).aestronglyMeasurable).2
    simpa only [G, Pi.mul_apply, mul_pow, Real.sq_sqrt (hr _)] using hg
  have heq (x) : F x*G x = r x*‖f x‖*‖g x‖ := by
    dsimp [F, G]
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (hr x)]
    ring
  have hI := hF.integrable_mul hG
  change Integrable (fun x => F x*G x) μ at hI
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => show 0 ≤ F x by dsimp [F]; positivity))
    (Filter.Eventually.of_forall (fun x => show 0 ≤ G x by dsimp [G]; positivity))
    (by simpa using hF) (by simpa using hG)
  refine ⟨by simpa only [heq] using hI, ?_⟩
  simpa only [heq, Real.rpow_two, ← Real.sqrt_eq_rpow, F, G, mul_pow,
    Real.sq_sqrt (hr _)] using hCS

/-- The exact half-factor scalar comparison from antisymmetry and the
positive pair moments. No endpoint mass or uncentered-moment relaxation
is substituted for the pair matrix. -/
theorem two_tilt_directional_pair_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g w₀ w₁ : Ω → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hw₀ : Measurable w₀) (hw₁ : Measurable w₁)
    (hi₀ : Integrable w₀ μ) (hi₁ : Integrable w₁ μ)
    (hfi₀ : Integrable (fun x => f x*w₀ x) μ)
    (hfi₁ : Integrable (fun x => f x*w₁ x) μ)
    (hn₀ : (∫ x, w₀ x ∂μ) = 1) (hn₁ : (∫ x, w₁ x ∂μ) = 1)
    (hF : Integrable (fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖*‖f q.1-f q.2‖^2) (μ.prod μ))
    (hG : Integrable (fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖*‖g q.1-g q.2‖^2) (μ.prod μ))
    (hpoint : ∀ x y, ‖w₁ x*w₀ y-w₀ x*w₁ y‖ ≤
      ((‖w₁ x*w₀ y‖+‖w₀ x*w₁ y‖)/2)*‖g x-g y‖) :
    ‖(∫ x, f x*w₁ x ∂μ)-(∫ x, f x*w₀ x ∂μ)‖ ≤
      (1/2 : ℝ)*
        Real.sqrt (∫ q : Ω × Ω, ‖w₀ q.1*w₁ q.2‖*‖f q.1-f q.2‖^2 ∂μ.prod μ)*
        Real.sqrt (∫ q : Ω × Ω, ‖w₀ q.1*w₁ q.2‖*‖g q.1-g q.2‖^2 ∂μ.prod μ) := by
  let R := fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖
  let F := fun q : Ω × Ω => f q.1-f q.2
  let G := fun q : Ω × Ω => g q.1-g q.2
  let P := fun q : Ω × Ω => R q*‖F q‖*‖G q‖
  have hRm : Measurable R := ((hw₀.comp measurable_fst).mul (hw₁.comp measurable_snd)).norm
  have hFm : Measurable F := (hf.comp measurable_fst).sub (hf.comp measurable_snd)
  have hGm : Measurable G := (hg.comp measurable_fst).sub (hg.comp measurable_snd)
  obtain ⟨hPi,hCS⟩ := weighted_complex_projection_product (μ.prod μ) R F G hRm hFm hGm
    (fun _ => norm_nonneg _) hF hG
  change Integrable P (μ.prod μ) at hPi
  have hPs : Integrable (fun q : Ω × Ω => P q.swap) (μ.prod μ) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hPi
  let J := fun q : Ω × Ω => (f q.1-f q.2)*(w₁ q.1*w₀ q.2-w₀ q.1*w₁ q.2)
  have hJ : ∀ q, ‖J q‖ ≤ (P q+P q.swap)/2 := by
    intro q
    dsimp only [J]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hpoint q.1 q.2) (norm_nonneg _)).trans_eq ?_
    dsimp [P, R, F, G]
    rw [norm_sub_rev (f q.2) (f q.1), norm_sub_rev (g q.2) (g q.1)]
    simp_rw [norm_mul]
    ring
  have hB := norm_integral_le_of_norm_le ((hPi.add hPs).div_const 2) (.of_forall hJ)
  have hPint : (∫ q : Ω × Ω, (P q+P q.swap)/2 ∂μ.prod μ) = ∫ q, P q ∂μ.prod μ := by
    rw [integral_div, integral_add hPi hPs, integral_prod_swap P]
    ring
  change ‖∫ q, J q ∂μ.prod μ‖ ≤ ∫ q, (P q+P q.swap)/2 ∂μ.prod μ at hB
  rw [hPint] at hB
  have hsym := (integral_twoTilt_mean_sub_symmetrize f w₀ w₁ hi₀ hi₁ hfi₀ hfi₁ hn₀ hn₁).2
  rw [hsym, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (∫ q, P q ∂μ.prod μ)/2 := div_le_div_of_nonneg_right hB (by norm_num)
    _ ≤ _ := by
      dsimp [P, R, F, G] at hCS ⊢
      nlinarith only [hCS]

/-- Source finite weighted second moments imply all entries of the actual
positive pair matrix are genuinely integrable. -/
theorem two_tilt_pair_entries_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (w₀ w₁ : Ω → ℂ)
    (hY : Measurable Y) (hw₀ : Measurable w₀) (hw₁ : Measurable w₁)
    (h₀ : Integrable (fun x => ‖w₀ x‖*(1+‖Y x‖^2)) μ)
    (h₁ : Integrable (fun x => ‖w₁ x‖*(1+‖Y x‖^2)) μ) :
    ∀ i j, Integrable (fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖ *
      ((Y q.1-Y q.2) i*(Y q.1-Y q.2) j)) (μ.prod μ) := by
  have hmass (w : Ω → ℂ) (hw : Measurable w)
      (hi : Integrable (fun x => ‖w x‖*(1+‖Y x‖^2)) μ) :
      Integrable (fun x => ‖w x‖) μ := by
    apply hi.mono' hw.norm.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (w x), sq_nonneg ‖Y x‖]
  have hsec (w : Ω → ℂ) (hw : Measurable w)
      (hi : Integrable (fun x => ‖w x‖*(1+‖Y x‖^2)) μ) :
      Integrable (fun x => ‖w x‖*‖Y x‖^2) μ := by
    apply hi.mono' (hw.norm.mul (hY.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖w x‖*‖Y x‖^2‖ ≤ ‖w x‖*(1+‖Y x‖^2)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖w x‖*‖Y x‖^2)]
    nlinarith [norm_nonneg (w x)]
  have hiP := ((hsec w₀ hw₀ h₀).mul_prod (hmass w₁ hw₁ h₁)).add
    ((hmass w₀ hw₀ h₀).mul_prod (hsec w₁ hw₁ h₁))
  have hnorm : Integrable (fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖*‖Y q.1-Y q.2‖^2)
      (μ.prod μ) := by
    apply (hiP.const_mul 2).mono' (by fun_prop)
    filter_upwards [] with q
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖w₀ q.1*w₁ q.2‖*‖Y q.1-Y q.2‖^2)]
    have hs : ‖Y q.1-Y q.2‖^2 ≤ 2*‖Y q.1‖^2+2*‖Y q.2‖^2 := by
      nlinarith [norm_sub_le (Y q.1) (Y q.2), norm_nonneg (Y q.1-Y q.2),
        sq_nonneg (‖Y q.1‖-‖Y q.2‖)]
    have hh := mul_le_mul_of_nonneg_left hs (norm_nonneg (w₀ q.1*w₁ q.2))
    simp only [norm_mul] at hh
    rw [norm_mul]
    change ‖w₀ q.1‖*‖w₁ q.2‖*‖Y q.1-Y q.2‖^2 ≤
      2*(‖w₀ q.1‖*‖Y q.1‖^2*‖w₁ q.2‖+‖w₀ q.1‖*(‖w₁ q.2‖*‖Y q.2‖^2))
    convert hh using 1
    ring
  apply integrable_coordinate_product_of_weighted_norm_sq
    (fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖) (fun q => Y q.1-Y q.2)
    (by fun_prop) (by fun_prop)
  simpa only [abs_of_nonneg (norm_nonneg _)] using hnorm

/-- Vector assembly with the exact pair operator and half factor. The
pointwise bound is supplied by `norm_twoTilt_product_sub_le` for normalized
exponential tilts; all other hypotheses are the source finite moments. -/
theorem two_tilt_vector_pair_operator_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (w₀ w₁ : Ω → ℂ)
    (hY : Measurable Y) (hw₀ : Measurable w₀) (hw₁ : Measurable w₁)
    (hi₀ : Integrable w₀ μ) (hi₁ : Integrable w₁ μ)
    (hn₀ : (∫ x, w₀ x ∂μ) = 1) (hn₁ : (∫ x, w₁ x ∂μ) = 1)
    (h₀ : Integrable (fun x => ‖w₀ x‖*(1+‖Y x‖^2)) μ)
    (h₁ : Integrable (fun x => ‖w₁ x‖*(1+‖Y x‖^2)) μ)
    (v : EuclideanSpace ℂ ι)
    (hpoint : ∀ x y, ‖w₁ x*w₀ y-w₀ x*w₁ y‖ ≤
      ((‖w₁ x*w₀ y‖+‖w₀ x*w₁ y‖)/2)*‖complexBilinearRealDot v (Y x-Y y)‖) :
    let C := weightedSecondMomentOperator (μ.prod μ)
      (fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖) (fun q => Y q.1-Y q.2)
    ‖twoTiltVectorMean μ Y w₁-twoTiltVectorMean μ Y w₀‖ ≤ (1/2 : ℝ)*‖C‖*‖v‖ := by
  classical
  let R := fun q : Ω × Ω => ‖w₀ q.1*w₁ q.2‖
  let U := fun q : Ω × Ω => Y q.1-Y q.2
  let C := weightedSecondMomentOperator (μ.prod μ) R U
  let W := twoTiltVectorMean μ Y w₁-twoTiltVectorMean μ Y w₀
  have hsecond := two_tilt_pair_entries_integrable μ Y w₀ w₁ hY hw₀ hw₁ h₀ h₁
  have hvec (w : Ω → ℂ) (hw : Measurable w)
      (hi : Integrable (fun x => ‖w x‖*(1+‖Y x‖^2)) μ) :
      Integrable (fun x => w x • realEuclideanComplexification (Y x)) μ := by
    apply hi.mono' (hw.smul (realEuclideanComplexification.continuous.measurable.comp hY)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖w x • realEuclideanComplexification (Y x)‖ ≤ ‖w x‖*(1+‖Y x‖^2)
    rw [norm_smul, realEuclideanComplexification.norm_map]
    nlinarith [norm_nonneg (w x), sq_nonneg (‖Y x‖-1)]
  have hv₀ := hvec w₀ hw₀ h₀
  have hv₁ := hvec w₁ hw₁ h₁
  have hdot (a : EuclideanSpace ℂ ι) (x y : EuclideanSpace ℝ ι) :
      complexBilinearRealDot a x-complexBilinearRealDot a y =
        complexBilinearRealDot a (x-y) := by
    simp [complexBilinearRealDot, Finset.sum_sub_distrib, mul_sub]
  have hpair (a : EuclideanSpace ℂ ι) (y : EuclideanSpace ℝ ι) :
      complexBilinearRealDot a y = complexCoordinatePairing (fun i => conj (a i)) y := by
    simp [complexBilinearRealDot, complexCoordinatePairing]
  have hdir (u : EuclideanSpace ℂ ι) (hu : ‖u‖ ≤ 1) :
      ‖inner ℂ u W‖ ≤ (1/2 : ℝ)*‖C‖*‖v‖ := by
    let f := fun x => complexBilinearRealDot (conjugateEuclideanVector u) (Y x)
    let g := fun x => complexBilinearRealDot v (Y x)
    have hfm : Measurable f := by
      dsimp [f]
      simp_rw [hpair]
      exact measurable_complexCoordinatePairing Y _
        (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hY)
    have hgm : Measurable g := by
      dsimp [g]
      simp_rw [hpair]
      exact measurable_complexCoordinatePairing Y _
        (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hY)
    have hfeq (q : Ω × Ω) : f q.1-f q.2 = complexCoordinatePairing (fun i => u i) (U q) := by
      dsimp [f, U]
      rw [hdot, hpair]
      simp [conjugateEuclideanVector]
    have hgeq (q : Ω × Ω) : g q.1-g q.2 = complexCoordinatePairing (fun i => conj (v i)) (U q) := by
      dsimp [g, U]
      rw [hdot, hpair]
    have hF : Integrable (fun q : Ω × Ω => R q*‖f q.1-f q.2‖^2) (μ.prod μ) := by
      simp_rw [hfeq]
      exact integrable_weighted_complexCoordinatePairing_norm_sq R U _ hsecond
    have hG : Integrable (fun q : Ω × Ω => R q*‖g q.1-g q.2‖^2) (μ.prod μ) := by
      simp_rw [hgeq]
      exact integrable_weighted_complexCoordinatePairing_norm_sq R U _ hsecond
    have hS (w : Ω → ℂ)
        (hi : Integrable (fun x => w x • realEuclideanComplexification (Y x)) μ) :
        Integrable (fun x => f x*w x) μ ∧
          (∫ x, f x*w x ∂μ) = inner ℂ u (twoTiltVectorMean μ Y w) := by
      let Q := innerSL ℂ u
      have he (x) : Q (w x • realEuclideanComplexification (Y x)) = f x*w x := by
        rw [map_smul, smul_eq_mul, mul_comm]
        congr 1
        simp [Q, f, complexBilinearRealDot, conjugateEuclideanVector,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, realEuclideanComplexification, mul_comm]
      refine ⟨by simpa only [he] using Q.integrable_comp hi, ?_⟩
      simp_rw [← he]
      exact Q.integral_comp_comm hi
    obtain ⟨hfi₀, hfval₀⟩ := hS w₀ hv₀
    obtain ⟨hfi₁, hfval₁⟩ := hS w₁ hv₁
    have hP (x y : Ω) : ‖w₁ x*w₀ y-w₀ x*w₁ y‖ ≤
        ((‖w₁ x*w₀ y‖+‖w₀ x*w₁ y‖)/2)*‖g x-g y‖ := by
      dsimp [g]
      rw [hdot]
      exact hpoint x y
    have hB := two_tilt_directional_pair_bound μ f g w₀ w₁ hfm hgm hw₀ hw₁
      hi₀ hi₁ hfi₀ hfi₁ hn₀ hn₁ hF hG hP
    rw [hfval₀, hfval₁, ← inner_sub_right] at hB
    have hQf : (∫ q : Ω × Ω, R q*‖f q.1-f q.2‖^2 ∂μ.prod μ) ≤ ‖C‖ := by
      have h := integral_weighted_complex_projection_sq_le_operator (μ.prod μ) R U (fun i => u i) hsecond
      simp_rw [← hfeq] at h
      have hnorm : (∑ i, ‖u i‖^2) ≤ 1 := by rw [← EuclideanSpace.norm_sq_eq]; nlinarith [norm_nonneg u]
      exact h.trans (by simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg C))
    have hQg : (∫ q : Ω × Ω, R q*‖g q.1-g q.2‖^2 ∂μ.prod μ) ≤ ‖C‖*‖v‖^2 := by
      have h := integral_weighted_complex_projection_sq_le_operator (μ.prod μ) R U
        (fun i => conj (v i)) hsecond
      simp_rw [← hgeq] at h
      simpa only [Complex.norm_conj, ← EuclideanSpace.norm_sq_eq] using h
    have hQf0 : 0 ≤ ∫ q : Ω × Ω, R q*‖f q.1-f q.2‖^2 ∂μ.prod μ := integral_nonneg (fun _ => by dsimp [R]; positivity)
    have hQg0 : 0 ≤ ∫ q : Ω × Ω, R q*‖g q.1-g q.2‖^2 ∂μ.prod μ := integral_nonneg (fun _ => by dsimp [R]; positivity)
    have hprod := mul_le_mul hQf hQg hQg0 (norm_nonneg C)
    have hroot : Real.sqrt (∫ q : Ω × Ω, R q*‖f q.1-f q.2‖^2 ∂μ.prod μ)*
        Real.sqrt (∫ q : Ω × Ω, R q*‖g q.1-g q.2‖^2 ∂μ.prod μ) ≤ ‖C‖*‖v‖ := by
      apply le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg C) (norm_nonneg v))
      rw [mul_pow, Real.sq_sqrt hQf0, Real.sq_sqrt hQg0, mul_pow]
      nlinarith only [hprod]
    exact hB.trans (by nlinarith only [hroot])
  change ‖W‖ ≤ (1/2 : ℝ)*‖C‖*‖v‖
  by_cases hz : W = 0
  · rw [hz, norm_zero]
    positivity
  let u := (↑(‖W‖⁻¹) : ℂ) • W
  have hWa : 0 < ‖W‖ := norm_pos_iff.2 hz
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hWa.ne']
  have he : ‖inner ℂ u W‖ = ‖W‖ := by
    unfold u
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K, norm_pow]
    change ‖W‖⁻¹*‖(↑‖W‖ : ℂ)‖^2 = ‖W‖
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg W), pow_two, ← mul_assoc,
      inv_mul_cancel₀ hWa.ne', one_mul]
  have hk := hdir u hu
  rw [he] at hk
  exact hk

/-- Current `lem:twotilts` for the actual two normalized exponential
weights. The exact source pair matrix is retained, with operator norm and
constant one half. No interpolated partition, sector bound, or smallness
assumption occurs. -/
theorem means_of_two_complex_tilts (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (φ₀ φ₁ : Ω → ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι)
    (hY : Measurable Y) (hφ₀ : Measurable φ₀) (hφ₁ : Measurable φ₁)
    (hφ : ∀ x, φ₁ x-φ₀ x = c+complexBilinearRealDot v (Y x))
    (hZ₀ : partition μ (Complex.exp ∘ φ₀) ≠ 0)
    (hZ₁ : partition μ (Complex.exp ∘ φ₁) ≠ 0)
    (hm₀ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ φ₀) x‖*(1+‖Y x‖^2)) μ)
    (hm₁ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ φ₁) x‖*(1+‖Y x‖^2)) μ) :
    let ρ₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
    let ρ₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
    let C := weightedSecondMomentOperator (μ.prod μ)
      (fun q : Ω × Ω => ‖ρ₀ q.1*ρ₁ q.2‖) (fun q => Y q.1-Y q.2)
    ‖twoTiltVectorMean μ Y ρ₁-twoTiltVectorMean μ Y ρ₀‖ ≤ (1/2 : ℝ)*‖C‖*‖v‖ := by
  dsimp only
  apply two_tilt_vector_pair_operator_bound μ Y
    (normalizedDensity μ (Complex.exp ∘ φ₀)) (normalizedDensity μ (Complex.exp ∘ φ₁)) hY
    (hφ₀.cexp.div_const _) (hφ₁.cexp.div_const _)
    (integrable_normalizedDensity (integrable_of_partition_ne_zero hZ₀))
    (integrable_normalizedDensity (integrable_of_partition_ne_zero hZ₁))
    (integral_normalizedDensity hZ₀) (integral_normalizedDensity hZ₁) hm₀ hm₁ v
  exact norm_twoTilt_product_sub_le μ Y φ₀ φ₁ c v hφ

/-- The source second-moment hypothesis gives ordinary integrability of the
complex weighted signal, before any integral is rearranged. -/
theorem weighted_signal_integrable_of_source_moment (μ : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ ι) (w : Ω → ℂ)
    (hY : Measurable Y) (hw : Measurable w)
    (hi : Integrable (fun x => ‖w x‖*(1+‖Y x‖^2)) μ) :
    Integrable (fun x => w x • realEuclideanComplexification (Y x)) μ := by
  apply hi.mono' (hw.smul (realEuclideanComplexification.continuous.measurable.comp hY)).aestronglyMeasurable
  filter_upwards [] with x
  change ‖w x • realEuclideanComplexification (Y x)‖ ≤ ‖w x‖*(1+‖Y x‖^2)
  rw [norm_smul, realEuclideanComplexification.norm_map]
  nlinarith [norm_nonneg (w x), sq_nonneg (‖Y x‖-1)]

/-- The literal single-integral formulation displayed in `lem:twotilts`. -/
theorem means_of_two_complex_tilts_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (φ₀ φ₁ : Ω → ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι)
    (hY : Measurable Y) (hφ₀ : Measurable φ₀) (hφ₁ : Measurable φ₁)
    (hφ : ∀ x, φ₁ x-φ₀ x = c+complexBilinearRealDot v (Y x))
    (hZ₀ : partition μ (Complex.exp ∘ φ₀) ≠ 0)
    (hZ₁ : partition μ (Complex.exp ∘ φ₁) ≠ 0)
    (hm₀ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ φ₀) x‖*(1+‖Y x‖^2)) μ)
    (hm₁ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ φ₁) x‖*(1+‖Y x‖^2)) μ) :
    let ρ₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
    let ρ₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
    let C := weightedSecondMomentOperator (μ.prod μ)
      (fun q : Ω × Ω => ‖ρ₀ q.1*ρ₁ q.2‖) (fun q => Y q.1-Y q.2)
    ‖∫ x, (ρ₁ x-ρ₀ x) • realEuclideanComplexification (Y x) ∂μ‖ ≤
      (1/2 : ℝ)*‖C‖*‖v‖ := by
  let ρ₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
  let ρ₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
  have hi₀ := weighted_signal_integrable_of_source_moment μ Y ρ₀ hY (hφ₀.cexp.div_const _) hm₀
  have hi₁ := weighted_signal_integrable_of_source_moment μ Y ρ₁ hY (hφ₁.cexp.div_const _) hm₁
  have he : (∫ x, (ρ₁ x-ρ₀ x) • realEuclideanComplexification (Y x) ∂μ) =
      twoTiltVectorMean μ Y ρ₁-twoTiltVectorMean μ Y ρ₀ := by
    simp_rw [sub_smul]
    exact integral_sub hi₁ hi₀
  change ‖∫ x, (ρ₁ x-ρ₀ x) • realEuclideanComplexification (Y x) ∂μ‖ ≤
    (1/2 : ℝ)*‖weightedSecondMomentOperator (μ.prod μ)
      (fun q : Ω × Ω => ‖ρ₀ q.1*ρ₁ q.2‖) (fun q => Y q.1-Y q.2)‖*‖v‖
  rw [he]
  exact means_of_two_complex_tilts μ Y φ₀ φ₁ c v hY hφ₀ hφ₁ hφ hZ₀ hZ₁ hm₀ hm₁

/-- Exact source generality of `lem:twotilts`: no measurability assumption
on the exponents is added. Nonzero ordinary partition integrals force
genuine integrability; measurable logarithmic representatives preserve the
affine difference and all actual posterior densities almost everywhere. -/
theorem means_of_two_complex_tilts_source (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → EuclideanSpace ℝ ι) (φ₀ φ₁ : Ω → ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι)
    (hY : Measurable Y)
    (hφ : ∀ x, φ₁ x-φ₀ x = c+complexBilinearRealDot v (Y x))
    (hZ₀ : partition μ (Complex.exp ∘ φ₀) ≠ 0)
    (hZ₁ : partition μ (Complex.exp ∘ φ₁) ≠ 0)
    (hm₀ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ φ₀) x‖*(1+‖Y x‖^2)) μ)
    (hm₁ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ φ₁) x‖*(1+‖Y x‖^2)) μ) :
    let ρ₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
    let ρ₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
    let C := weightedSecondMomentOperator (μ.prod μ)
      (fun q : Ω × Ω => ‖ρ₀ q.1*ρ₁ q.2‖) (fun q => Y q.1-Y q.2)
    ‖∫ x, (ρ₁ x-ρ₀ x) • realEuclideanComplexification (Y x) ∂μ‖ ≤
      (1/2 : ℝ)*‖C‖*‖v‖ := by
  classical
  have he := (integrable_of_partition_ne_zero hZ₀).aestronglyMeasurable.aemeasurable
  let q := he.mk (Complex.exp ∘ φ₀)
  let qsafe := fun x => if q x = 0 then (1 : ℂ) else q x
  have hq : Measurable q := he.measurable_mk
  have hsafe : Measurable qsafe := Measurable.ite
    (measurableSet_eq_fun hq measurable_const) measurable_const hq
  have hsafe0 (x) : qsafe x ≠ 0 := by simp [qsafe]; split_ifs <;> simp_all
  have hsafeAE : qsafe =ᵐ[μ] Complex.exp ∘ φ₀ := by
    filter_upwards [he.ae_eq_mk] with x hx
    have hqx : q x = Complex.exp (φ₀ x) := hx.symm
    have hqn : q x ≠ 0 := by rw [hqx]; exact Complex.exp_ne_zero _
    simpa [qsafe, hqn] using hqx
  let ψ₀ := fun x => Complex.log (qsafe x)
  let ψ₁ := fun x => ψ₀ x+(c+complexBilinearRealDot v (Y x))
  have hψ₀ : Measurable ψ₀ := Complex.measurable_log.comp hsafe
  have hdot : Measurable (fun x => complexBilinearRealDot v (Y x)) := by
    unfold complexBilinearRealDot
    fun_prop
  have hψ₁ : Measurable ψ₁ := hψ₀.add (measurable_const.add hdot)
  have hdiff : ∀ x, ψ₁ x-ψ₀ x = c+complexBilinearRealDot v (Y x) := by
    intro x
    dsimp [ψ₁]
    ring
  have hexp₀ : Complex.exp ∘ ψ₀ =ᵐ[μ] Complex.exp ∘ φ₀ := by
    filter_upwards [hsafeAE] with x hx
    dsimp only [Function.comp_def, ψ₀]
    rw [Complex.exp_log (hsafe0 x)]
    exact hx
  have hexp₁ : Complex.exp ∘ ψ₁ =ᵐ[μ] Complex.exp ∘ φ₁ := by
    filter_upwards [hexp₀] with x hx
    dsimp only [Function.comp_def] at hx ⊢
    dsimp [ψ₁]
    rw [Complex.exp_add, hx, ← Complex.exp_add]
    congr 1
    rw [← hφ x]
    ring
  have hpart₀ : partition μ (Complex.exp ∘ ψ₀) = partition μ (Complex.exp ∘ φ₀) :=
    integral_congr_ae hexp₀
  have hpart₁ : partition μ (Complex.exp ∘ ψ₁) = partition μ (Complex.exp ∘ φ₁) :=
    integral_congr_ae hexp₁
  have hρ₀ : normalizedDensity μ (Complex.exp ∘ ψ₀) =ᵐ[μ]
      normalizedDensity μ (Complex.exp ∘ φ₀) := by
    filter_upwards [hexp₀] with x hx
    simp only [normalizedDensity, hpart₀, hx]
  have hρ₁ : normalizedDensity μ (Complex.exp ∘ ψ₁) =ᵐ[μ]
      normalizedDensity μ (Complex.exp ∘ φ₁) := by
    filter_upwards [hexp₁] with x hx
    simp only [normalizedDensity, hpart₁, hx]
  have hmi₀ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ ψ₀) x‖*(1+‖Y x‖^2)) μ :=
    hm₀.congr (by filter_upwards [hρ₀] with x hx; rw [hx])
  have hmi₁ : Integrable (fun x => ‖normalizedDensity μ (Complex.exp ∘ ψ₁) x‖*(1+‖Y x‖^2)) μ :=
    hm₁.congr (by filter_upwards [hρ₁] with x hx; rw [hx])
  have hb := means_of_two_complex_tilts_integral μ Y ψ₀ ψ₁ c v hY hψ₀ hψ₁ hdiff
    (hpart₀.trans_ne hZ₀) (hpart₁.trans_ne hZ₁) hmi₀ hmi₁
  have hmean : (∫ x, (normalizedDensity μ (Complex.exp ∘ ψ₁) x-
      normalizedDensity μ (Complex.exp ∘ ψ₀) x) • realEuclideanComplexification (Y x) ∂μ) =
      ∫ x, (normalizedDensity μ (Complex.exp ∘ φ₁) x-
      normalizedDensity μ (Complex.exp ∘ φ₀) x) • realEuclideanComplexification (Y x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hρ₀, hρ₁] with x hx₀ hx₁
    rw [hx₀, hx₁]
  have hprod₀ := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hρ₀
  have hprod₁ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hρ₁
  have hmat : realWeightedSecondMoment (μ.prod μ)
      (fun q : Ω × Ω => ‖normalizedDensity μ (Complex.exp ∘ ψ₀) q.1*
        normalizedDensity μ (Complex.exp ∘ ψ₁) q.2‖) (fun q => Y q.1-Y q.2) =
      realWeightedSecondMoment (μ.prod μ)
      (fun q : Ω × Ω => ‖normalizedDensity μ (Complex.exp ∘ φ₀) q.1*
        normalizedDensity μ (Complex.exp ∘ φ₁) q.2‖) (fun q => Y q.1-Y q.2) := by
    funext i j
    apply integral_congr_ae
    filter_upwards [hprod₀, hprod₁] with q hq₀ hq₁
    rw [hq₀, hq₁]
  dsimp only at hb ⊢
  rw [hmean] at hb
  unfold weightedSecondMomentOperator at hb ⊢
  rw [hmat] at hb
  exact hb

end SqrtDiffusion.CurrentUpper
