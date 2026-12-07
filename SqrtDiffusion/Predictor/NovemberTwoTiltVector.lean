import SqrtDiffusion.Predictor.NovemberTwoTiltDirectional

/-! Vector comparison assembled from the two unit-direction endpoint moments. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace SqrtDiffusion.Posterior

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι

private theorem dot_sub_signal (u : F) (x y : E) :
    complexBilinearRealDot u (x-y) =
      complexBilinearRealDot u x-complexBilinearRealDot u y := by
  simp only [complexBilinearRealDot,PiLp.sub_apply,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]

omit [Fintype ι] in
private theorem conjugate_conjugate_vector (u : F) :
    conjugateEuclideanVector (conjugateEuclideanVector u) = u := by
  apply PiLp.ext
  intro i
  simp [conjugateEuclideanVector]

def twoTiltVectorMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → E) (w : Ω → ℂ) : F :=
  ∫ x, w x • realEuclideanComplexification (Y x) ∂μ

/-- The full vector secant is bounded by the endpoint directional budgets,
not by a radial trace estimate. -/
theorem norm_twoTilt_vectorMean_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → E) (φ₀ φ₁ : Ω → ℂ) (c : ℂ) (v : F)
    (hφ : ∀ x, φ₁ x-φ₀ x = c+complexBilinearRealDot v (Y x))
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    let w₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
    let w₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
    (∀ w ∈ ({w₀,w₁} : Set (Ω → ℂ)), Integrable w μ ∧ (∫ x, w x ∂μ) = 1 ∧
      (∫ x, ‖w x‖ ∂μ) ≤ M ∧
      Integrable (fun x => w x • realEuclideanComplexification (Y x)) μ ∧
      (∀ u : F, ‖u‖ ≤ 1 →
        Integrable (fun x => ‖w x‖*‖complexBilinearRealDot u (Y x)‖^2) μ ∧
        (∫ x, ‖w x‖*‖complexBilinearRealDot u (Y x)‖^2 ∂μ) ≤ L)) →
    ‖twoTiltVectorMean μ Y w₁-twoTiltVectorMean μ Y w₀‖ ≤ (2*M*L)*‖v‖ := by
  classical
  dsimp only
  intro h
  let w₀ := normalizedDensity μ (Complex.exp ∘ φ₀)
  let w₁ := normalizedDensity μ (Complex.exp ∘ φ₁)
  obtain ⟨h₀,hn₀,hm₀,hi₀,hL₀⟩ := h w₀ (by simp [w₀])
  obtain ⟨h₁,hn₁,hm₁,hi₁,hL₁⟩ := h w₁ (by simp [w₁])
  let W := twoTiltVectorMean μ Y w₁-twoTiltVectorMean μ Y w₀
  let a := ‖v‖
  let v' := (↑a⁻¹ : ℂ) • v
  have ha : 0 ≤ a := norm_nonneg _
  have hv' : ‖v'‖ ≤ 1 := by
    change ‖(↑a⁻¹:ℂ) • v‖ ≤ 1
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ha)]
    change a⁻¹*a ≤ 1
    by_cases hz : a = 0
    · simp [hz]
    · simp [inv_mul_cancel₀ hz]
  have hv : (a : ℂ) • v' = v := by
    by_cases hz : a = 0
    · have hzero : v = 0 := norm_eq_zero.mp hz
      simp [v',hzero,hz]
    · change (a:ℂ) • ((↑(a⁻¹) : ℂ) • v) = v
      rw [smul_smul]
      have hz' : (a:ℂ)*(↑(a⁻¹):ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hz
      rw [hz',one_smul]
  have hh (u : F) (hu : ‖u‖ ≤ 1) :
      ‖inner ℂ u W‖ ≤ a*M*(2*L) := by
    let f (x : Ω) := complexBilinearRealDot (conjugateEuclideanVector u) (Y x)
    let g (x : Ω) := complexBilinearRealDot v' (Y x)
    have hU : ‖conjugateEuclideanVector u‖ ≤ 1 := by simpa only [norm_conjugateEuclideanVector]
    have hS (w : Ω → ℂ)
        (hw : Integrable (fun x => w x • realEuclideanComplexification (Y x)) μ) :
        Integrable (fun x => f x*w x) μ ∧
          (∫ x, f x*w x ∂μ) = inner ℂ u (twoTiltVectorMean μ Y w) := by
      let Q := innerSL ℂ u
      have he (x : Ω) : Q (w x • realEuclideanComplexification (Y x)) = f x*w x := by
        rw [map_smul,smul_eq_mul, mul_comm]
        congr 1
        simp only [f,complexBilinearRealDot_eq_inner,conjugate_conjugate_vector]
        rfl
      constructor
      · simpa only [he] using Q.integrable_comp hw
      · simp_rw [← he]
        exact Q.integral_comp_comm hw
    obtain ⟨hf₀,hf0eq⟩ := hS w₀ hi₀
    obtain ⟨hf₁,hf1eq⟩ := hS w₁ hi₁
    have hB (w : Ω → ℂ)
        (hLw : ∀ u : F, ‖u‖ ≤ 1 →
          Integrable (fun x => ‖w x‖*‖complexBilinearRealDot u (Y x)‖^2) μ ∧
          (∫ x, ‖w x‖*‖complexBilinearRealDot u (Y x)‖^2 ∂μ) ≤ L) :
        Integrable (fun x => ‖w x‖*(‖f x‖^2+‖g x‖^2)) μ ∧
          (∫ x, ‖w x‖*(‖f x‖^2+‖g x‖^2) ∂μ) ≤ 2*L := by
      obtain ⟨hfi,hfb⟩ := hLw _ hU
      obtain ⟨hgi,hgb⟩ := hLw _ hv'
      change Integrable (fun x => ‖w x‖*‖f x‖^2) μ at hfi
      change Integrable (fun x => ‖w x‖*‖g x‖^2) μ at hgi
      simp_rw [mul_add]
      refine ⟨hfi.add hgi,?_⟩
      rw [integral_add hfi hgi, two_mul]
      exact add_le_add hfb hgb
    obtain ⟨hbi₀,hb₀⟩ := hB w₀ hL₀
    obtain ⟨hbi₁,hb₁⟩ := hB w₁ hL₁
    have hpoint (x y : Ω) :
        ‖w₁ x*w₀ y-w₀ x*w₁ y‖ ≤
          a*((‖w₁ x‖*‖w₀ y‖+‖w₀ x‖*‖w₁ y‖)/2)*‖g x-g y‖ := by
      have hq := norm_twoTilt_product_sub_le μ Y φ₀ φ₁ c v hφ x y
      change ‖w₁ x*w₀ y-w₀ x*w₁ y‖ ≤
        ((‖w₁ x*w₀ y‖+‖w₀ x*w₁ y‖)/2)*‖complexBilinearRealDot v (Y x-Y y)‖ at hq
      have hvv : complexBilinearRealDot v (Y x-Y y) = (a:ℂ) * (g x-g y) := by
        rw [← hv,complexBilinearRealDot_smul,dot_sub_signal]
      rw [hvv,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha] at hq
      exact hq.trans_eq (by ring)
    have hk := norm_twoTilt_directionalMean_sub_le f g w₀ w₁ ha hM
      (mul_nonneg (by norm_num) hL) h₀ h₁ hf₀ hf₁ hn₀ hn₁ hm₀ hm₁ hbi₀ hbi₁ hb₀ hb₁ hpoint
    rw [hf0eq,hf1eq,← inner_sub_right] at hk
    exact hk
  change ‖W‖ ≤ (2*M*L)*a
  by_cases hz : W = 0
  · rw [hz,norm_zero]; positivity
  let u := (↑(‖W‖⁻¹) : ℂ) • W
  have hWa : 0 < ‖W‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hWa.ne']
  have he : ‖inner ℂ u W‖ = ‖W‖ := by
    unfold u
    rw [inner_smul_left,norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K, norm_pow]
    change ‖W‖⁻¹ * ‖(↑‖W‖:ℂ)‖^2 = ‖W‖
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg W), pow_two, ← mul_assoc,
      inv_mul_cancel₀ hWa.ne',one_mul]
  have hk := hh u hu
  rw [he] at hk
  exact hk.trans_eq (by ring)

end SqrtDiffusion.Posterior
