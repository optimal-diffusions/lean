import SqrtDiffusion.Predictor.NovemberExactFlowCauchyIdentification
import SqrtDiffusion.Predictor.NovemberRealStartFrobenius

/-! The covariance half of (P2). The complex displacement Jacobian
restricts exactly to the physical posterior covariance. Fatou closes the
true exponential-likelihood slice, including integrability, at the limit. -/
noncomputable section
open MeasureTheory Set Filter SqrtDiffusion.Posterior
open scoped ENNReal Topology
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

private theorem positive_real_damping (r : ℝ) : 0 < ((Complex.exp (r:ℂ))^2).re := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos (Real.exp_pos r) _

set_option maxHeartbeats 800000 in
/-- At a real elapsed time and real displacement, the complex displacement
derivative is exactly the physical posterior covariance on real vectors.
The Euler reference point and subtracted reference drift are held fixed. -/
theorem centeredVelocity_displacementDerivative_real (hp : MemLp id 2 prior)
    (s r : ℝ) (z Δ : E) :
    let A := fderiv ℂ (fun v : CF => centeredVelocity prior s z ((r:ℂ),v))
      (startComplexification Δ)
    (A.restrictScalars ℝ).comp startComplexification =
      startComplexification.comp
        (Channel.posteriorCovariance prior (s+r) (channelEulerPoint prior s r z Δ)) := by
  dsimp only
  let v : CF := startComplexification Δ
  have hD : 0 < ((Complex.exp (r:ℂ))^2).re := positive_real_damping r
  have hZ : channelComplexTiltPartition prior s z ((r:ℂ),v) ≠ 0 :=
    channelComplexTiltPartition_real_ne_zero prior s r z Δ
  have hParam : DifferentiableAt ℂ (fun d : CF => ((r:ℂ),d)) v := by fun_prop
  have hV : DifferentiableAt ℂ (fun d : CF => centeredVelocity prior s z ((r:ℂ),d)) v :=
    (differentiableAt_centeredVelocity prior s z hD hZ).comp v hParam
  have hComplex := (hV.hasFDerivAt.restrictScalars ℝ).comp Δ
    (startComplexification (ι := ι)).hasFDerivAt
  have hPoint : HasFDerivAt (channelEulerPoint prior s r z)
      (ContinuousLinearMap.id ℝ E) Δ := by
    change HasFDerivAt (fun u : E => z + (Real.exp r-1) • Channel.posteriorMean prior s z + u)
      (ContinuousLinearMap.id ℝ E) Δ
    exact (hasFDerivAt_id Δ).const_add _
  have hCov := (Channel.hasFDerivAt_posteriorMean prior hp (s+r)
    (channelEulerPoint prior s r z Δ)).comp Δ hPoint
  rw [ContinuousLinearMap.comp_id] at hCov
  have hReal := (startComplexification (ι := ι)).hasFDerivAt.comp Δ
    (hCov.sub_const (Real.exp r • Channel.posteriorMean prior s z))
  exact hComplex.unique (hReal.congr_of_eventuallyEq
    (Eventually.of_forall fun u => centeredVelocity_real prior s r z u))

set_option maxHeartbeats 800000 in
/-- The entrywise Frobenius norm of the complex displacement matrix
equals the real physical covariance norm. There is no dimension loss. -/
theorem posteriorCovarianceFrobenius_eq_spatialMatrix_real (hp : MemLp id 2 prior)
    (s r : ℝ) (z Δ : E) :
    Real.sqrt (frobeniusSq
      (channelCovarianceMatrix prior (s+r) (channelEulerPoint prior s r z Δ))) =
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z
        (channelComplexRealParameter r Δ)) := by
  rw [← startFrobenius_posteriorCovariance prior,
    ← centeredVelocity_displacementDerivative_real prior hp s r z Δ,
    startFrobenius_comp_complexification]
  congr 1
  funext i j
  exact (centeredVelocity_displacementDerivative_matrix prior s r z
    (startComplexification Δ) (positive_real_damping r)
    (channelComplexTiltPartition_real_ne_zero prior s r z Δ) i j).symm

private theorem continuous_centeredPotentialIntegrand_displacement (s : ℝ) (z : E)
    (t : ℂ) (p : ℝ) (x : E) :
    Continuous (fun Δ : CF => centeredPotentialIntegrand prior s z (t,Δ) p x) := by
  have hB : Continuous (fun Δ : CF => centeredLikelihood prior s z (t,Δ) x) := by
    simp_rw [centeredLikelihood_eq_source]
    exact (continuous_const.add (continuous_const.mul
      (complexBilinearRealDotCLM (Channel.posteriorFluctuation prior s z x)).continuous)).sub
      continuous_const
  unfold centeredPotentialIntegrand
  exact ((Complex.continuous_re.comp hB).add (Complex.continuous_im.comp hB).abs).const_mul p

set_option maxHeartbeats 800000 in
/-- Fatou closes the true Picard slice. No modulus, dominating envelope,
or assumption about integrability at the limiting displacement is needed. -/
theorem isClosed_centeredPicardSlice (s : ℝ) (z : E) (t : ℂ) (p ℓ R : ℝ) :
    IsClosed (centeredPicardSlice prior s z t p ℓ R) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u P hu hP
  let μ := Channel.posterior prior s z
  let f := fun Δ : CF => fun x : E => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x)
  let g := fun Δ x => ENNReal.ofReal (f Δ x)
  have hf (Δ : CF) : Measurable (f Δ) := Real.continuous_exp.measurable.comp
    (centeredPotentialIntegrand_measurable prior s z (t,Δ) p)
  have hf₀ (Δ : CF) : 0 ≤ᵐ[μ] f Δ := ae_of_all _ fun x => Real.exp_nonneg _
  have ht (x : E) : Tendsto (fun n => g (u n) x) atTop (𝓝 (g P x)) :=
    ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_centeredPotentialIntegrand_displacement prior s z t p x))).continuousAt.tendsto).comp hP
  have hb (n : ℕ) : (∫⁻ x, g (u n) x ∂μ) ≤ ENNReal.ofReal (Real.exp ℓ) := by
    dsimp only [g]
    rw [← ofReal_integral_eq_lintegral_ofReal (hu n).2.1 (hf₀ (u n))]
    exact ENNReal.ofReal_le_ofReal (hu n).2.2
  have hL : (∫⁻ x, g P x ∂μ) ≤ ENNReal.ofReal (Real.exp ℓ) := by
    calc
      _ = ∫⁻ x, liminf (fun n => g (u n) x) atTop ∂μ := by
        apply lintegral_congr
        intro x
        exact (ht x).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, g (u n) x ∂μ) atTop :=
        lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hf (u n)))
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hb)
  have hI : Integrable (f P) μ := ⟨(hf P).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hf₀ P)).mpr (lt_of_le_of_lt hL ENNReal.ofReal_lt_top)⟩
  refine ⟨le_of_tendsto hP.norm (Eventually.of_forall fun n => (hu n).1),hI,?_⟩
  change (∫ x, f P x ∂μ) ≤ Real.exp ℓ
  rw [integral_eq_lintegral_of_nonneg_ae (hf₀ P) (hf P).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_nonneg ℓ))

/-- Closedness transfers an eventual slice bound to the actual Picard limit. -/
theorem centeredPicardLimit_mem_closedSlice (s : ℝ) (z : E) {t : ℂ} {p ℓ R : ℝ}
    {P : ℂ → CF} {T : Set ℂ}
    (hP : TendstoUniformlyOn (centeredPicardIterate prior s z) P atTop T) (ht : t ∈ T)
    (hSlices : ∀ᶠ n in atTop, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R) :
    P t ∈ centeredPicardSlice prior s z t p ℓ R :=
  (isClosed_centeredPicardSlice prior s z t p ℓ R).mem_of_tendsto
    (hP.tendsto_at ht) hSlices

set_option maxHeartbeats 800000 in
/-- Transfer the complex slice bound to the named physical probability flow.
This bridge needs neither scalar tail slack nor Cauchy estimates: it uses
only convergence in the true slices and the real centered ODE. -/
theorem posteriorCovarianceFrobenius_exactFlow_le_of_picardLimit {D s H : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (z : E) {γ τ p ℓ R F W : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ)
    (hShort : H+2*γ*(H+τ) ≤ 1/4)
    (hF : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (hW : Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
      ∂Channel.posterior prior s z) ≤ W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    {P : ℂ → CF}
    (hP : TendstoUniformlyOn (centeredPicardIterate prior s z) P atTop
      (centeredPicardTimeDomain H γ τ))
    (hZero : P 0 = 0)
    (hReal : ∀ r ∈ Icc (0:ℝ) H, HasDerivAt (fun u : ℝ => picardRealPart (P (u:ℂ)))
      (realCenteredPicardVelocity prior s z r (picardRealPart (P (r:ℂ)))) r)
    (hSlices : ∀ t ∈ centeredPicardTimeDomain H γ τ,
      ∀ᶠ n in atTop, centeredPicardIterate prior s z n t ∈
        centeredPicardSlice prior s z t p ℓ R) :
    let e := Real.exp 1
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    ∀ r, (hr : r ∈ Icc (0:ℝ) H) →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+r)
        (exactFlow prior hD hm (le_add_of_nonneg_right hH) z
          ⟨s+r, ⟨le_add_of_nonneg_right hr.1, add_le_add_right hr.2 s⟩⟩))) ≤
        e^2*((e+J)*F+W*Tail) := by
  dsimp only
  let Q : ℝ → E := fun u => picardRealPart (P (u:ℂ))
  have hQ0 : Q 0 = 0 := by simp [Q,hZero]
  have hEq := exactFlow_eq_eulerPoint_of_centeredODE prior hD hm hH z hQ0 hReal
  intro r hr
  have ht : (r:ℂ) ∈ centeredPicardTimeDomain H γ τ :=
    ⟨r,hr,Metric.mem_closedBall_self
      (mul_nonneg (by positivity : 0 ≤ 2*γ) (add_nonneg hr.1 hτ.le))⟩
  obtain ⟨δ,hδ⟩ := centeredPicardLimit_mem_real_range prior s z hP ht
  have hQ : Q r = δ := by
    change picardRealPart (P (r:ℂ)) = δ
    rw [← hδ,picardRealPart_complexification]
  have hSlice := centeredPicardLimit_mem_closedSlice prior s z hP ht (hSlices _ ht)
  have hJac := (centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ hF hW hSmall
    ((norm_le_of_mem_centeredPicardTimeDomain hγ.le ht).trans (hShort.trans (by norm_num)))
    (positive_real_damping r) hSlice).2.2
  rw [hEq r hr,hQ,posteriorCovarianceFrobenius_eq_spatialMatrix_real prior
    (SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment prior hm)]
  change complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z
    ((r:ℂ),realEuclideanComplexification δ)) ≤ _
  rw [hδ]
  exact hJac

set_option maxHeartbeats 1200000 in
/-- The true exponential slice of every ideal iterate, including those
after the available finite retention tests. This exposes the deterministic
geometric bootstrap without tying it to a particular choice of limit. -/
theorem centeredPicardIterates_mem_slices_of_retainedStart (initial : Set E) (s : ℝ) (z : E)
    {H γ τ p ℓ c K F W A B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hc : 0 < c) (hK : 0 < K)
    (hCaps : PicardStartingCaps prior s z c K F W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    (N : ℕ) (hz : z ∈ picardRetainedStart prior initial s H γ τ p ℓ (N+1)) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let R := H'*Real.sqrt K
    let e := Real.exp 1
    let M := (8/c+4)*p*e*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ 1/4 → 2*p*(e+e^2)*H' ≤ c/4 →
    Real.sqrt (e^2*(F*J)) ≤ A → e^2*((e+J)*F+W*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K → M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    ∀ n t, t ∈ T → centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p (ℓ-1) R := by
  dsimp only
  intro hShort hMoment hVel hJac hContraction hAr hSlack
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  let R := H'*Real.sqrt K
  let M := (8/c+4)*p*Real.exp 1*Real.sqrt K
  have hp₀ : 0 ≤ p := by linarith
  have hH' : 0 ≤ H' := by dsimp [H']; positivity
  have hH₁ : H' ≤ 1 := hShort.trans (by norm_num)
  have hA₀ : 0 ≤ A := (Real.sqrt_nonneg _).trans hVel
  obtain ⟨h0,hRad,_⟩ := centeredPicardTimeDomain_radial H γ τ hH hγ hτ
  have hTime (t : ℂ) (ht : t ∈ T) : ‖t‖ ≤ H' ∧ 0 < ((Complex.exp t)^2).re :=
    ⟨norm_le_of_mem_centeredPicardTimeDomain hγ.le ht,
      centeredPicardTimeDomain_posDamping hγ.le hShort ht⟩
  have hEach (t : ℂ) (ht : t ∈ T) (Δ : CF) (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ R) :
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧ ‖centeredVelocity prior s z (t,Δ)‖ ≤ A ∧
        complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B := by
    obtain ⟨hn,hv,hj⟩ := centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ
      hCaps.frob hCaps.fourth hSmall ((hTime t ht).1.trans hH₁) (hTime t ht).2 hΔ
    exact ⟨hn,hv.trans hVel,hj.trans hJac⟩
  have hV t ht Δ hΔ := (hEach t ht Δ hΔ).2.1
  have hWeak := (retainedPicardSlices_and_size prior initial s z hH hγ hτ hp₀ hc hK.le
    hA₀ hAr hCaps.trace hCaps.eulerInt hCaps.eulerExp (N+1) hz hH₁ hMoment hV).2
  have hStrict (j : ℕ) (hj : j ≤ N) (t : ℂ) (ht : t ∈ T) :
      centeredPicardIterate prior s z j t ∈ centeredPicardSlice prior s z t p (ℓ-2) R :=
    strictSlice_of_testedRound prior initial s z (Nat.lt_succ_of_le hj) hz ht
      (hWeak j (Nat.lt_succ_of_le hj) t ht)
  have hB₀ : 0 ≤ B := (Real.sqrt_nonneg _).trans
    (hEach 0 (interior_subset h0) _ (hWeak 0 (by omega) 0 (interior_subset h0))).2.2
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hSize : A*H' ≤ R := by
    rw [mul_comm A H']
    exact mul_le_mul_of_nonneg_left hAr hH'
  refine centeredPicardIterate_bootstrap prior s z T p ℓ R hp₀ hA₀ hB₀ hH' hRad
    hTime hV (fun t ht Δ hΔ => ⟨(hEach t ht Δ hΔ).1,(hEach t ht Δ hΔ).2.2⟩)
    N hM₀ hContraction hSize hSlack hStrict ?_ ?_
  · intro t ht Δ hΔ
    exact integrable_centeredPotential_on_unitDisk prior s z t Δ hp₀ hc hK.le hH' hH₁
      (hTime t ht).1 hΔ hCaps.trace hMoment hCaps.eulerInt hCaps.eulerExp
  · intro t ht Δ Δ' hΔ hΔ'
    apply centeredPotential_displacement_lipschitz_on_disk prior s z t Δ Δ'
      hp₀ hc hK hH' hH₁ (hTime t ht).1 _ hCaps.trace hMoment hCaps.eulerInt hCaps.eulerExp
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact hΔ
    · exact hΔ'

set_option maxHeartbeats 1200000 in
/-- The physical covariance half of (P2) from the actual finite retention
tests and general starting caps. It is uniform in real time on the closed
physical interval and has no dimensional conversion factor. -/
theorem posteriorCovarianceFrobenius_exactFlow_le_of_retainedStart {D H : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (initial : Set E) (s : ℝ) (z : E)
    {γ τ p ℓ c K F W A B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hc : 0 < c) (hK : 0 < K)
    (hInit : ∀ z₀ ∈ initial, PicardStartingCaps prior s z₀ c K F W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    (N : ℕ) (hz : z ∈ picardRetainedStart prior initial s H γ τ p ℓ (N+1)) :
    let H' := H+2*γ*(H+τ)
    let e := Real.exp 1
    let M := (8/c+4)*p*e*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ 1/4 → 2*p*(e+e^2)*H' ≤ c/4 →
    Real.sqrt (e^2*(F*J)) ≤ A → e^2*((e+J)*F+W*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K → M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    ∀ r, (hr : r ∈ Icc (0:ℝ) H) →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+r)
        (exactFlow prior hD hm (le_add_of_nonneg_right hH) z
          ⟨s+r, ⟨le_add_of_nonneg_right hr.1, add_le_add_right hr.2 s⟩⟩))) ≤ B := by
  dsimp only
  intro hShort hMoment hVel hJac hContraction hAr hSlack
  let T := centeredPicardTimeDomain H γ τ
  let R := (H+2*γ*(H+τ))*Real.sqrt K
  have hCaps := hInit z
    (retainedStart_subset_initial initial T (picardStartScore prior s p) (ℓ-2) (N+1) hz)
  obtain ⟨P,hConv,hZero,_,hReal,_⟩ := centeredPicard_solution_of_retainedStart prior
    initial s z hH hγ hτ hp hℓ hc hK hInit hSmall N hz
      hShort hMoment hVel hJac hContraction hAr hSlack
  have hAll := centeredPicardIterates_mem_slices_of_retainedStart prior initial s z
    hH hγ hτ hp hℓ hc hK hCaps hSmall N hz
      hShort hMoment hVel hJac hContraction hAr hSlack
  have hLimit := posteriorCovarianceFrobenius_exactFlow_le_of_picardLimit prior
    hD hm z hH hγ hτ hp hℓ hShort hCaps.frob hCaps.fourth hSmall hConv hZero hReal
      (R := R) (fun t ht => Eventually.of_forall fun n =>
        centeredPicardSlice_mono prior s z t p R (by linarith : ℓ-1 ≤ ℓ) (hAll n t ht))
  intro r hr
  exact (hLimit r hr).trans hJac

/-- A literal source start supplies the concrete P1 and Frobenius caps.
The conclusion refers to the same named flow as the displacement theorem. -/
theorem posteriorCovarianceFrobenius_exactFlow_le_of_retainedSourceStart {D s H : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (z : E) {γ τ p ℓ K₀ F A B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hK₀ : 1 ≤ K₀)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) (N : ℕ)
    (hz : z ∈ picardRetainedStart prior (picardSourceStartingSet prior s K₀ F)
      s H γ τ p ℓ (N+1)) :
    let K := 32*K₀
    let H' := H+2*γ*(H+τ)
    let e := Real.exp 1
    let M := (8/(1/32)+4)*p*e*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ 1/4 → 2*p*(e+e^2)*H' ≤ (1/32)/4 →
    Real.sqrt (e^2*(F*J)) ≤ A → e^2*((e+J)*F+(160*K₀)*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K → M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    ∀ r, (hr : r ∈ Icc (0:ℝ) H) →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+r)
        (exactFlow prior hD hm (le_add_of_nonneg_right hH) z
          ⟨s+r, ⟨le_add_of_nonneg_right hr.1, add_le_add_right hr.2 s⟩⟩))) ≤ B :=
  posteriorCovarianceFrobenius_exactFlow_le_of_retainedStart prior hD hm
    (picardSourceStartingSet prior s K₀ F) s z hH hγ hτ hp hℓ
    (by norm_num) (by linarith) (picardStartingCaps_on_sourceStartingSet prior s hK₀)
    hSmall N hz

end SqrtDiffusion.Predictor.NovemberCausal
