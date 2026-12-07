import SqrtDiffusion.Predictor.NovemberSignedUniformMargins

/-! Probabilistic finite exclusion of the actual Picard retention tests
from explicit time, derivative, and starting-posterior margins. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The signed fixed-time calculation plus a quantitative net yields the
exceptional mass bound for the true finite Picard event. No fixed-time
transport-integral, differentiability of a likelihood ratio, or arbitrary
intermediate start condition occurs among the assumptions. -/
theorem measure_picardRetainedStart_exception_of_transport_margins
    (initial : Set E) (hInitial : MeasurableSet initial)
    (s H γ τ p ℓ : ℝ) (N : ℕ) (hp : 0 < p) (hprior : MemLp id 2 prior)
    (hH : 0 ≤ H) (hγ : 0 < γ) (hγ₀ : γ ≤ 1/16) (hτ : 0 < τ)
    {A L D F k ε T c K M mesh : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) (hF : 0 ≤ F) (hk : 0 ≤ k)
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hT : 0 ≤ T) (hc : 0 < c) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hmesh : 0 < mesh) (hMargin : M*mesh ≤ 1)
    (hCov : ∀ z ∈ initial, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (hTrace : ∀ z ∈ initial, |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ T)
    (hRadius : ∀ z ∈ initial,
      Integrable (fun x => Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2))
        (Channel.posterior prior s z) ∧
      (∫ x, Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2)
        ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let S := centeredPicardTimeDomain H γ τ
    let R := picardRetainedStart prior initial s H γ τ p ℓ
    let H' := H+2*γ*(H+τ)
    let scale := 4*p
    let e := Real.exp 1
    let J := scale*H'*(4*F+2*e*D)
    let w := (4*scale+16*scale^2)*H'^2
    let B := 4*scale*H'^2*T+scale^2*(2*e*(A*H'))^2+6*J^2+w*K/c
    let C := max (ENNReal.ofReal (Real.exp (M*((1+4*γ)*τ)))) (2*ENNReal.ofReal (Real.exp (B/2)))
    let Jnet := Nat.ceil (4*H'/mesh)+1
    H' ≤ 1/4 →
    scale*(2*e)*(L*H') ≤ ε → 4*e*A ≤ ε*k/15 →
    J ≤ 1/5 → w ≤ c →
    (∀ j < N, ∀ z ∈ R j, ∀ t ∈ S, ‖centeredPicardIterate prior s z j t‖ ≤ A*‖t‖) →
    (∀ j < N, ∀ z₀ ∈ R j, ∀ z₁ ∈ R j,
      ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k →
      ∀ t ∈ S, ‖centeredPicardIterate prior s z₁ j t-centeredPicardIterate prior s z₀ j t‖ ≤
        L*‖t‖*‖z₁-z₀‖) →
    (∀ j < N, ∀ z ∈ R j, ∀ t ∈ S,
      DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x j t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x j t) z) ≤ D*‖t‖) →
    (∀ j < N, ∀ z ∈ R j, ∀ t ∈ S, ∀ u ∈ S,
      |picardStartScore prior s p j t z-picardStartScore prior s p j u z| ≤ M*‖t-u‖) →
    (Channel.outputLaw prior s) (initial \ R N) ≤
      (N:ℝ≥0∞)*((Jnet*Jnet:ℕ):ℝ≥0∞)*(C/ENNReal.ofReal (Real.exp (ℓ-3))) := by
  dsimp only
  intro hQuarter hNear hFar hJac hExp hSize hPair hSpatial hMod
  let S := centeredPicardTimeDomain H γ τ
  let R := picardRetainedStart prior initial s H γ τ p ℓ
  let H' := H+2*γ*(H+τ)
  let scale := 4*p
  let e := Real.exp 1
  let J := scale*H'*(4*F+2*e*D)
  let w := (4*scale+16*scale^2)*H'^2
  let B := 4*scale*H'^2*T+scale^2*(2*e*(A*H'))^2+6*J^2+w*K/c
  let b := M*((1+4*γ)*τ)
  let C := max (ENNReal.ofReal (Real.exp b)) (2*ENNReal.ofReal (Real.exp (B/2)))
  have hH' : 0 ≤ H' := by unfold H'; positivity
  have hzero : (0:ℂ) ∈ S :=
    interior_subset (centeredPicardTimeDomain_radial H γ τ hH hγ hτ).1
  have hr (t : ℂ) (ht : t ∈ S) : ‖t‖ ≤ H' := norm_le_of_mem_centeredPicardTimeDomain hγ.le ht
  have hSub (j : ℕ) : R j ⊆ initial :=
    retainedStart_subset_initial initial S (picardStartScore prior s p) (ℓ-2) j
  have hRmeas (j : ℕ) (hj : j ≤ N) : MeasurableSet (R j) := by
    apply measurableSet_picardRetainedStart prior initial s H γ τ p ℓ j hInitial ⟨0,hzero⟩
    intro i hi z hz
    have hLips : LipschitzOnWith ⟨M,hM⟩ (fun t => picardStartScore prior s p i t z) S := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro t ht u hu
      rw [Real.dist_eq,dist_eq_norm]
      exact hMod i (by omega) z hz t ht u hu
    exact hLips.continuousOn
  apply measure_picardRetainedStart_exception_of_modulus prior initial s H γ τ p ℓ N
    hH' hmesh hM hMargin ⟨0,hzero⟩ hr hMod C
  intro j hj t ht
  obtain hSmall | hSign := small_or_positive_fluxCoeff_of_taper H γ τ t hγ.le hγ₀
    ((hr t ht).trans hQuarter) ht
  · have h := lintegral_picardStartScore_le_of_small_time prior (Channel.outputLaw prior s)
      initial s H γ τ p ℓ M b j t (by simp)
      (mul_le_mul_of_nonneg_left hSmall hM)
      (fun z hz => by simpa only [sub_zero] using hMod j hj z hz t ht 0 hzero)
    exact h.trans (le_max_left _ _)
  · have h := lintegral_picardStartScore_le_of_uniform_margins prior s p t j
      (R j) (hRmeas j hj.le) hprior hp hA hL hD hF hk hε₀ hε hT hc hK hH'
      (hr t ht) ((hr t ht).trans hQuarter)
      (fun σ hσ => hSign σ (by
        simp only [mem_insert_iff,mem_singleton_iff] at hσ
        rcases hσ with rfl|rfl <;> norm_num))
      (fun z hz => hSize j hj z hz t ht)
      (fun z₀ h₀ z₁ h₁ hk => hPair j hj z₀ h₀ z₁ h₁ hk t ht)
      (fun z hz => hSpatial j hj z hz t ht)
      (fun z hz => hCov z (hSub j hz)) (fun z hz => hTrace z (hSub j hz))
      (fun z hz => hRadius z (hSub j hz)) hNear hFar hJac hExp
    exact h.trans (le_max_right _ _)

end SqrtDiffusion.Predictor.NovemberCausal
