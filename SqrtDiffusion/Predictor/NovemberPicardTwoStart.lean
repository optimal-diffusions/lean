import SqrtDiffusion.Predictor.NovemberTwoStartCaps

/-! The endpoint-only secant propagates through finite Picard recursion.
The two starts are never joined by a segment in the retained start set. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

private theorem eulerPoint_difference_bound (s : ℝ) (t : ℂ) (z₀ z₁ : E)
    (D₀ D₁ : F) :
    ‖channelComplexEulerPoint prior s z₁ (t,D₁)-channelComplexEulerPoint prior s z₀ (t,D₀)‖ ≤
      ‖z₁-z₀‖ + ‖Complex.exp t-1‖*
        ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ + ‖D₁-D₀‖ := by
  have he : channelComplexEulerPoint prior s z₁ (t,D₁)-channelComplexEulerPoint prior s z₀ (t,D₀) =
      realEuclideanComplexification (z₁-z₀)+(Complex.exp t-1) •
        realEuclideanComplexification (Channel.posteriorMean prior s z₁-
          Channel.posteriorMean prior s z₀)+(D₁-D₀) := by
    unfold channelComplexEulerPoint
    simp only [map_sub,smul_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [norm_smul,LinearIsometry.norm_map,LinearIsometry.norm_map]))
    le_rfl)

private theorem centeredVelocity_twoStart_affine_bound (s : ℝ) (t : ℂ) (z₀ z₁ : E)
    (D₀ D₁ : F) {M L k e α μ : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hk : 0 ≤ k) (he : 0 ≤ e) (hα : 0 ≤ α)
    (ht : 0 < ((Complex.exp t)^2).re) (htE : ‖Complex.exp t‖ ≤ e)
    (htα : ‖Complex.exp t-1‖ ≤ α)
    (h₀ : StartTiltBounds prior s z₀ (t,D₀) M L)
    (h₁ : StartTiltBounds prior s z₁ (t,D₁) M L)
    (hm : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k)
    (hm' : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ μ*‖z₁-z₀‖) :
    let B := 2*M*(2*L+2*M*k^2)*e^2
    let C := B*(1+α*μ)+e*μ
    ‖centeredVelocity prior s z₁ (t,D₁)-centeredVelocity prior s z₀ (t,D₀)‖ ≤
      C*‖z₁-z₀‖+B*‖D₁-D₀‖ := by
  dsimp only
  let K := 2*M*(2*L+2*M*k^2)
  let δ := ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖
  let d := ‖z₁-z₀‖
  let b := ‖D₁-D₀‖
  have hK : 0 ≤ K := by unfold K; positivity
  have hPoint := eulerPoint_difference_bound prior s t z₀ z₁ D₀ D₁
  have hA : ‖channelComplexEulerPoint prior s z₁ (t,D₁)-channelComplexEulerPoint prior s z₀ (t,D₀)‖ ≤
      d+α*(μ*d)+b :=
    hPoint.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul htα hm' (norm_nonneg _) hα)) le_rfl)
  have h := norm_centeredVelocity_twoStart_le prior s t z₀ z₁ D₀ D₁ ht hM hL hk h₀ h₁ hm
  dsimp only at h
  rw [norm_smul,← Complex.norm_exp] at h
  apply h.trans
  calc
    _ ≤ e*(K*(e*(d+α*(μ*d)+b))+μ*d) := by
      apply mul_le_mul htE
      · exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul htE hA (norm_nonneg _) he) hK) hm'
      · positivity
      · exact he
    _ = _ := by dsimp only [K,d,b]; ring

/-- Brownian time follows the actual radial Picard segment. If the endpoint
budgets hold for the input rounds and the dimension-free coefficient
satisfies (BHle1/2), all these finite iterates have the stated near-start
secant. The comparison assumes no regularity at intermediate starts. -/
theorem norm_centeredPicardIterate_twoStart_le (s : ℝ) (z₀ z₁ : E)
    {M L F₀ k e α H : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hF₀ : 0 ≤ F₀)
    (hk : 0 ≤ k) (he : 0 ≤ e) (hα : 0 ≤ α) (_hH : 0 ≤ H)
    (hcov₀ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₀)) ≤ F₀)
    (hcov₁ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₁)) ≤ F₀)
    (hm : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k)
    (T : Set ℂ) (N : ℕ)
    (hRad : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hT : ∀ t ∈ T, ‖t‖ ≤ H ∧ 0 < ((Complex.exp t)^2).re ∧
      ‖Complex.exp t‖ ≤ e ∧ ‖Complex.exp t-1‖ ≤ α)
    (hCaps : ∀ j < N, ∀ t ∈ T,
      StartTiltBounds prior s z₀ (t,centeredPicardIterate prior s z₀ j t) M L ∧
      StartTiltBounds prior s z₁ (t,centeredPicardIterate prior s z₁ j t) M L)
    (hI : ∀ j < N, ∀ t ∈ T,
      IntervalIntegrable (centeredPicardIntegrand prior s z₀
        (centeredPicardIterate prior s z₀ j) t) volume 0 1 ∧
      IntervalIntegrable (centeredPicardIntegrand prior s z₁
        (centeredPicardIterate prior s z₁ j) t) volume 0 1) :
    let μ := 4*F₀+4*k^2
    let B := 2*M*(2*L+2*M*k^2)*e^2
    let C := B*(1+α*μ)+e*μ
    B*H ≤ 1/2 →
    ∀ j ≤ N, ∀ t ∈ T,
      ‖centeredPicardIterate prior s z₁ j t-centeredPicardIterate prior s z₀ j t‖ ≤
        2*C*‖t‖*‖z₁-z₀‖ := by
  dsimp only
  intro hSmall
  let μ := 4*F₀+4*k^2
  let B := 2*M*(2*L+2*M*k^2)*e^2
  let C := B*(1+α*μ)+e*μ
  let d := ‖z₁-z₀‖
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hm' : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ μ*d :=
    norm_posteriorMean_twoStart_le prior s z₀ z₁ hF₀ hk hcov₀ hcov₁ hm
  intro j
  induction j with
  | zero =>
    intro _ t _
    change ‖(0:F)-0‖ ≤ 2*C*‖t‖*d
    rw [sub_self,norm_zero]
    positivity
  | succ j ih =>
    intro hj t ht
    have hj' : j < N := by omega
    obtain ⟨hi₀,hi₁⟩ := hI j hj' t ht
    let P := centeredPicardIterate prior s z₁ j
    let Q := centeredPicardIterate prior s z₀ j
    let I₁ := centeredPicardIntegrand prior s z₁ P t
    let I₀ := centeredPicardIntegrand prior s z₀ Q t
    have hpt (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
        ‖I₁ r-I₀ r‖ ≤ 2*C*d := by
      let v := (r:ℂ)*t
      have hv : v ∈ T := hRad t ht r hr
      obtain ⟨hvH,hvD,hve,hvα⟩ := hT v hv
      obtain ⟨hQ,hP⟩ := hCaps j hj' v hv
      have hV := centeredVelocity_twoStart_affine_bound prior s v z₀ z₁ (Q v) (P v)
        hM hL hk he hα hvD hve hvα hQ hP hm hm'
      change ‖I₁ r-I₀ r‖ ≤ C*d+B*‖P v-Q v‖ at hV
      have hh := ih (by omega) v hv
      change ‖P v-Q v‖ ≤ 2*C*‖v‖*d at hh
      refine hV.trans (add_le_add_right (mul_le_mul_of_nonneg_left hh hB) _ |>.trans ?_)
      have hS : B*‖v‖ ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left hvH hB).trans hSmall
      have hprod := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2*C*d by positivity)
      nlinarith only [hprod]
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun r => I₁ r-I₀ r) (C := 2*C*d) (fun r hr => by
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
        exact hpt r ⟨hr.1.le,hr.2⟩)
    change ‖centeredPicardStep prior s z₁ P t-centeredPicardStep prior s z₀ Q t‖ ≤ 2*C*‖t‖*d
    rw [centeredPicardStep,centeredPicardStep,← smul_sub,← intervalIntegral.integral_sub hi₁ hi₀,norm_smul]
    have hum : ‖∫ r in (0:ℝ)..1, I₁ r-I₀ r‖ ≤ 2*C*d := by simpa using hInt
    exact (mul_le_mul_of_nonneg_left hum (norm_nonneg t)).trans_eq (by ring)

end SqrtDiffusion.Predictor.NovemberCausal
