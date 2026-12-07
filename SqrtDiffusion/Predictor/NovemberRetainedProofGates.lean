import SqrtDiffusion.Predictor.NovemberRetainedGeometricCaps
import SqrtDiffusion.Predictor.NovemberTransportExclusion

/-! Match the geometric and modulus inputs of the exceptional-mass
theorem to the exact already-retained iterate and its starting moments. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem picardRetained_timeMod_of_inputs (s : ℝ) (z : E)
    {H γ τ p ℓ c K A : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 ≤ A) (hAr : A ≤ Real.sqrt K)
    {F W : ℝ} (h : PicardStartingCaps prior s z c K F W) (N : ℕ) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let R := H'*Real.sqrt K
    H' ≤ 1/4 → 2*p*(Real.exp 1+(Real.exp 1)^2)*H' ≤ c/4 →
    (∀ i < N, ∀ t ∈ T, centeredPicardIterate prior s z i t ∈ centeredPicardSlice prior s z t p ℓ R) →
    (∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧ ‖centeredVelocity prior s z (t,Δ)‖ ≤ A) →
    ∀ t ∈ T, ∀ u ∈ T,
      |picardStartScore prior s p N t z-picardStartScore prior s p N u z| ≤
        ((12/c+12)*p*K*(2*Real.exp 1+(Real.exp 1)^2))*‖t-u‖ := by
  dsimp only
  intro hShort hSmall hSlices hV t ht u hu
  cases N with
  | zero =>
    let H' := H+2*γ*(H+τ)
    have hH' : 0 ≤ H' := by unfold H'; positivity
    change |centeredPotential prior s z (t,0) p-centeredPotential prior s z (u,0) p| ≤ _
    apply centeredPotential_time_lipschitz_on_disk prior s z (t,0) (u,0) hp hc hK hH'
      (hShort.trans (by norm_num)) h.trace _ _ hSmall h.eulerInt h.eulerExp
    · intro y hy
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with eq|eq
      · subst y
        exact ⟨norm_le_of_mem_centeredPicardTimeDomain hγ.le ht,by rw [norm_zero]; positivity⟩
      · subst y
        exact ⟨norm_le_of_mem_centeredPicardTimeDomain hγ.le hu,by rw [norm_zero]; positivity⟩
    · change ‖(0:CF)-0‖ ≤ _
      simp only [sub_self,norm_zero]; positivity
  | succ i =>
    have hh := centeredPotential_iterate_time_modulus prior s z hH hγ hτ hp hc hK
      (⟨A,hA⟩ : NNReal) i h.trace h.eulerInt h.eulerExp
      hShort hSmall hAr (fun j hj t ht => hSlices j (by omega) t ht) hV (i+1) le_rfl t ht u hu
    exact hh

/-- The quantitative endpoint pair supplied by previous retained inputs.
Legitimate Picard integrability is discharged from the local C¹ iteration,
not required as an independent hypothesis. -/
theorem picardRetained_pair_of_inputs (s : ℝ) (z₀ z₁ : E)
    {H γ τ F L k : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hF : 0 ≤ F) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hF₀ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₀)) ≤ F)
    (hF₁ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₁)) ≤ F)
    (hm : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k)
    (N : ℕ) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let μ := 4*F+4*k^2
    let E₀ := Real.exp 1
    let B := 2*2*(2*L+2*2*k^2)*E₀^2
    let C := B*(1+(2*H')*μ)+E₀*μ
    H' ≤ 1/4 → B*H' ≤ 1/2 →
    (∀ i < N, ∀ t ∈ T,
      StartTiltBounds prior s z₀ (t,centeredPicardIterate prior s z₀ i t) 2 L ∧
      StartTiltBounds prior s z₁ (t,centeredPicardIterate prior s z₁ i t) 2 L) →
    ∀ t ∈ T, ‖centeredPicardIterate prior s z₁ N t-centeredPicardIterate prior s z₀ N t‖ ≤
      2*C*‖t‖*‖z₁-z₀‖ := by
  dsimp only
  intro hShort hSmall hCaps t ht
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  have hH' : 0 ≤ H' := by unfold H'; positivity
  have hRad := (centeredPicardTimeDomain_radial H γ τ hH hγ hτ).2.1
  have hDamp (t : ℂ) (ht : t ∈ T) : 0 < ((Complex.exp t)^2).re :=
    centeredPicardTimeDomain_posDamping hγ.le hShort ht
  have htime (v : ℂ) (hv : v ∈ T) :
      ‖v‖ ≤ H' ∧ 0 < ((Complex.exp v)^2).re ∧
        ‖Complex.exp v‖ ≤ Real.exp 1 ∧ ‖Complex.exp v-1‖ ≤ 2*H' := by
    have hV : ‖v‖ ≤ H' := norm_le_of_mem_centeredPicardTimeDomain hγ.le hv
    have h₁ : ‖v‖ ≤ 1 := hV.trans (hShort.trans (by norm_num))
    exact ⟨hV,hDamp v hv,by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h₁),
      (Complex.norm_exp_sub_one_le h₁).trans (mul_le_mul_of_nonneg_left hV (by norm_num))⟩
  have hI (z : E) (hPart : ∀ i < N, ∀ v ∈ T,
      channelComplexTiltPartition prior s z (v,centeredPicardIterate prior s z i v) ≠ 0)
      (i : ℕ) (hi : i < N) (v : ℂ) (hv : v ∈ T) :
      IntervalIntegrable (centeredPicardIntegrand prior s z (centeredPicardIterate prior s z i) v)
        volume 0 1 := by
    have hcont : ContinuousOn (centeredPicardIterate prior s z i) T := by
      intro v hv
      have hh := contDiffAt_centeredPicardIterate_joint prior s z T N hRad hDamp hPart i hi.le v hv
      have hPair : Continuous (fun w : ℂ => (z,w)) := continuous_const.prodMk continuous_id
      exact (hh.continuousAt.comp hPair.continuousAt).continuousWithinAt
    exact intervalIntegrable_centeredPicardIntegrand prior s z _ v T hcont (hRad v hv)
      (fun r hr => ⟨hDamp _ (hRad v hv r hr),hPart i hi _ (hRad v hv r hr)⟩)
  have hh := norm_centeredPicardIterate_twoStart_le prior s z₀ z₁
    (by norm_num : (0:ℝ) ≤ 2) hL hF hk (Real.exp_nonneg _) (by positivity : 0 ≤ 2*H') hH'
    hF₀ hF₁ hm T N hRad htime hCaps
    (fun i hi v hv => ⟨hI z₀ (fun j hj u hu => (hCaps j hj u hu).1.partition_ne_zero) i hi v hv,
      hI z₁ (fun j hj u hu => (hCaps j hj u hu).2.partition_ne_zero) i hi v hv⟩) hSmall
  exact hh N le_rfl t ht


/-- The quantitative real-start derivative on the actual closed taper,
with the previous input partitions and covariance caps. -/
theorem picardRetained_spatial_of_inputs (s : ℝ) (z : E)
    {H γ τ F B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hp : MemLp id 2 prior)
    (hFrob : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (N : ℕ) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let C := B*(1+(2*H')*F)+(Real.exp 1)*F
    H' ≤ 1/4 → B*H' ≤ 1/2 →
    (∀ i < N, ∀ t ∈ T,
      let Δ := centeredPicardIterate prior s z i t
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B) →
    ∀ t ∈ T,
      DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x N t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x N t) z) ≤ 2*C*‖t‖ := by
  dsimp only
  intro hShort hSmall hCaps t ht
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  let α := 2*H'
  have hα : 0 ≤ α := by unfold α H'; positivity
  have hRad := (centeredPicardTimeDomain_radial H γ τ hH hγ hτ).2.1
  have htime (v : ℂ) (hv : v ∈ T) :
      ‖v‖ ≤ H' ∧ 0 < ((Complex.exp v)^2).re ∧
        ‖Complex.exp v‖ ≤ Real.exp 1 ∧ ‖Complex.exp v-1‖ ≤ α := by
    have hV : ‖v‖ ≤ H' := norm_le_of_mem_centeredPicardTimeDomain hγ.le hv
    have h₁ : ‖v‖ ≤ 1 := hV.trans (hShort.trans (by norm_num))
    exact ⟨hV,centeredPicardTimeDomain_posDamping hγ.le hShort hv,
      by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h₁),
      (Complex.norm_exp_sub_one_le h₁).trans (mul_le_mul_of_nonneg_left hV (by norm_num))⟩
  exact centeredPicardIterate_spatial_derivative_of_caps prior s z hp hB hF
    (Real.exp_nonneg _) hα hFrob T N hRad htime hCaps hSmall N le_rfl t ht

end SqrtDiffusion.Predictor.NovemberCausal
