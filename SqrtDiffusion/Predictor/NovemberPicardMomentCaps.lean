import SqrtDiffusion.Predictor.NovemberPicardTimeDomain

/-! Attach actual posterior moment and trace budgets to the retained
Picard solution, without assuming regularity of the integral operator. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

private theorem exp_re_sq_le_e_sq {t : ℂ} (ht : ‖t‖ ≤ 1) :
    (Real.exp t.re)^2 ≤ (Real.exp 1)^2 := by
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm t).trans ht)

theorem centeredPicardSlice_velocity_jacobian_caps (s : ℝ) (z : EuclideanSpace ℝ ι)
    {p ℓ R F W : ℝ} (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ)
    (hF : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (hW : Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
      ∂Channel.posterior prior s z) ≤ W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    {t : ℂ} (ht : ‖t‖ ≤ 1) (hD : 0 < ((Complex.exp t)^2).re)
    {Δ : EuclideanSpace ℂ ι} (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ R) :
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ)
      )
    channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
      ‖centeredVelocity prior s z (t,Δ)‖ ≤ Real.sqrt ((Real.exp 1)^2*(F*J)) ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤
        (Real.exp 1)^2*((Real.exp 1+J)*F+W*Tail) := by
  let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
  let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
  obtain ⟨_,he,hb⟩ := hΔ
  have h₀ : 0 ≤ 2*Real.exp (4*ℓ/p)-2 := by
    have hh := Real.one_le_exp (show 0 ≤ 4*ℓ/p by positivity)
    linarith
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hF₀ : 0 ≤ F := (Real.sqrt_nonneg _).trans hF
  have hW₀ : 0 ≤ W := (Real.sqrt_nonneg _).trans hW
  have hT₀ : 0 ≤ Tail := Real.sqrt_nonneg _
  have hZ : channelComplexTiltPartition prior s z (t,Δ) ≠ 0 := by
    have hh := (centeredLikelihood_normalizer prior s z (t,Δ) hp he hb hSmall).1
    intro hz
    rw [centeredLikelihood_partition,hz,mul_zero,norm_zero] at hh
    norm_num at hh
  refine ⟨hZ,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    refine (centeredLikelihood_velocity_sq prior s z (t,Δ) hp he hb hSmall).trans ?_
    exact mul_le_mul (exp_re_sq_le_e_sq ht) (mul_le_mul_of_nonneg_right hF hJ)
      (mul_nonneg (Real.sqrt_nonneg _) hJ) (sq_nonneg _)
  · refine (centeredLikelihood_spatial_jacobian_le prior s z (t,Δ) hD hp he hb hSmall).trans ?_
    apply mul_le_mul (exp_re_sq_le_e_sq ht)
    · exact add_le_add (mul_le_mul_of_nonneg_left hF (add_nonneg (Real.exp_nonneg _) hJ))
        (mul_le_mul_of_nonneg_right hW hT₀)
    · exact add_nonneg (mul_nonneg (add_nonneg (Real.exp_nonneg _) hJ) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) hT₀)
    · positivity

theorem integrable_centeredPotential_on_unitDisk (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) (Δ : EuclideanSpace ℂ ι) {p c K H : ℝ}
    (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hH₁ : H ≤ 1) (ht : ‖t‖ ≤ H) (hΔ : ‖Δ‖ ≤ H*Real.sqrt K)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hsmall : 2*p*(Real.exp 1+(Real.exp 1)^2)*H ≤ c/4)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hEbd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
      (Channel.posterior prior s z) := by
  obtain ⟨hA,hD,hB⟩ := potential_unit_disk_coefficients (t,Δ) hp hK hH hH₁ ht hΔ hsmall
  have hn := (centeredPotential_displacement_envelope prior s z (t,Δ)
    hp hc hK hTrace hA hD hB hE hEbd).1
  apply hn.mono' (Real.continuous_exp.measurable.comp
    (centeredPotentialIntegrand_measurable prior s z (t,Δ) p)).aestronglyMeasurable
  filter_upwards with x
  rw [Function.comp_apply,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))


/-- The quantitative Picard/Cauchy part at a start retained through the
finite cutoff. The input moments and smallness margins are explicit. -/
theorem centeredPicardTimeDomain_solution_of_source_moments (s : ℝ) (z : EuclideanSpace ℝ ι)
    {H γ τ₀ p ℓ c K F W A B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hc : 0 < c) (hK : 0 < K)
    (hF : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (hW : Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
      ∂Channel.posterior prior s z) ≤ W)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hEbd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    (N : ℕ) :
    let T := centeredPicardTimeDomain H γ τ₀
    let H' := H+2*γ*(H+τ₀)
    let R := H'*Real.sqrt K
    let M := (8/c+4)*p*Real.exp 1*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ (1:ℝ)/4 → 2*p*(Real.exp 1+(Real.exp 1)^2)*H' ≤ c/4 →
    Real.sqrt ((Real.exp 1)^2*(F*J)) ≤ A →
    (Real.exp 1)^2*((Real.exp 1+J)*F+W*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K →
    M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    (∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p (ℓ-2) R) →
    ∃ P : ℂ → EuclideanSpace ℂ ι,
      TendstoUniformlyOn (centeredPicardIterate prior s z) P Filter.atTop T ∧
      P 0 = 0 ∧
      (∀ t ∈ interior T, HasDerivAt P (centeredVelocity prior s z (t,P t)) t) ∧
      (∀ τ ∈ Icc (0:ℝ) H, ∀ n : ℕ,
        ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,P t)) (τ:ℂ)‖ ≤
          n.factorial*A/(γ*(τ+τ₀))^n) := by
  dsimp only
  intro hShort hMargin hA hB hq hASize hSlack hRetained
  let T := centeredPicardTimeDomain H γ τ₀
  let H' := H+2*γ*(H+τ₀)
  let R := H'*Real.sqrt K
  let M := (8/c+4)*p*Real.exp 1*Real.sqrt K
  have hp₀ : 0 ≤ p := by linarith
  have hH' : 0 ≤ H' := by dsimp [H']; positivity
  have hH₁ : H' ≤ 1 := hShort.trans (by norm_num)
  have hA₀ : 0 ≤ A := (Real.sqrt_nonneg _).trans hA
  have hF₀ : 0 ≤ F := (Real.sqrt_nonneg _).trans hF
  have hW₀ : 0 ≤ W := (Real.sqrt_nonneg _).trans hW
  have hJ := Real.one_le_exp (show 0 ≤ 4*ℓ/p by positivity)
  have hJ' : 0 ≤ 2*Real.exp (4*ℓ/p)-2 := by linarith
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hSize : A*H' ≤ R := by
    dsimp [R]
    rw [mul_comm A H']
    exact mul_le_mul_of_nonneg_left hASize hH'
  have heach (t : ℂ) (ht : t ∈ T) (Δ : EuclideanSpace ℂ ι)
      (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ R) :=
    centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ hF hW hSmall
      ((norm_le_of_mem_centeredPicardTimeDomain hγ.le ht).trans hH₁)
      (centeredPicardTimeDomain_posDamping hγ.le hShort ht) hΔ
  refine centeredPicardTimeDomain_solution_of_retained prior s z
    (R := R) (M := M) hH hγ hτ₀ hp₀ hA₀ hB₀ hM₀ N
    hShort hq hSize hSlack hRetained
    (fun t ht Δ hΔ => (heach t ht Δ hΔ).2.1.trans hA)
    (fun t ht Δ hΔ => ⟨(heach t ht Δ hΔ).1,(heach t ht Δ hΔ).2.2.trans hB⟩)
    ?_ ?_
  · intro t ht Δ hΔ
    exact integrable_centeredPotential_on_unitDisk prior s z t Δ hp₀ hc hK.le hH' hH₁
      (norm_le_of_mem_centeredPicardTimeDomain hγ.le ht) hΔ hTrace hMargin hE hEbd
  · intro t ht Δ Δ' hΔ hΔ'
    apply centeredPotential_displacement_lipschitz_on_disk prior s z t Δ Δ'
      hp₀ hc hK hH' hH₁ (norm_le_of_mem_centeredPicardTimeDomain hγ.le ht)
      _ hTrace hMargin hE hEbd
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact hΔ
    · exact hΔ'

end SqrtDiffusion.Predictor.NovemberCausal
