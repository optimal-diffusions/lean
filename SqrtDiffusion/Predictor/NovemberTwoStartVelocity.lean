import SqrtDiffusion.Predictor.NovemberPriorStart
import SqrtDiffusion.Predictor.NovemberTwoTiltVector
import SqrtDiffusion.Predictor.NovemberDirectionalMoments

/-! Endpoint-only two-start comparison for the actual centered field. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

private def rWeight (s : ℝ) (z : E) (p : EulerTiltParameter ι) : E → ℂ :=
  normalizedDensity prior (channelAbsolutePriorWeight prior s z p)

private def displacedSignal (s : ℝ) (m : E) (x : E) : E := Real.exp s • x-m

private theorem measurable_displacedSignal (s : ℝ) (m : E) :
    Measurable (displacedSignal s m) := by unfold displacedSignal; fun_prop

private theorem dot_add_signal (u : F) (x y : E) :
    complexBilinearRealDot u (x+y) =
      complexBilinearRealDot u x+complexBilinearRealDot u y := by
  simp only [complexBilinearRealDot,PiLp.add_apply,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]

private theorem measurable_dot (u : F) {X : E → E} (hX : Measurable X) :
    Measurable (fun x => complexBilinearRealDot u (X x)) := by
  simp_rw [complexBilinearRealDot_eq_inner]
  exact ((innerSL ℂ (conjugateEuclideanVector u)).continuous.measurable.comp
    (realEuclideanComplexification.continuous.measurable.comp hX))

private theorem integrable_rWeight (s : ℝ) (z : E) (p : EulerTiltParameter ι)
    (ht : 0 < ((Complex.exp p.1)^2).re) :
    Integrable (rWeight prior s z p) prior := by
  have hi := integrable_channelAbsolutePriorWeight_mul prior s z p ht
    (V := fun _ => (1:ℂ)) aestronglyMeasurable_const
    (C := 1) (by norm_num) (ae_of_all _ fun _ => by simp)
  simpa only [rWeight,mul_one] using integrable_channelAbsolutePriorNormalized_mul prior s z p hi

private theorem integrable_rWeightProjectionSq (s : ℝ) (z m : E) (p : EulerTiltParameter ι)
    (ht : 0 < ((Complex.exp p.1)^2).re) (u : F) :
    Integrable (fun x => ‖rWeight prior s z p x‖*
      ‖complexBilinearRealDot u (displacedSignal s m x)‖^2) prior := by
  let g (x : E) := ‖complexBilinearRealDot u (displacedSignal s m x)‖^2
  have hg : Measurable g :=
    (measurable_dot u (measurable_displacedSignal s m)).norm.pow_const 2
  have hG (x : E) : g x ≤ (2*‖u‖^2*(1+‖m‖^2))*(1+‖Real.exp s • x‖^2) := by
    have hx : ‖displacedSignal s m x‖ ≤ ‖Real.exp s • x‖+‖m‖ := norm_sub_le _ _
    have hs := (norm_complexBilinearRealDot_le u (displacedSignal s m x)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg u))
    refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ?_
    rw [mul_pow]
    have hq : (‖Real.exp s • x‖+‖m‖)^2 ≤ 2*(1+‖m‖^2)*(1+‖Real.exp s • x‖^2) := by
      nlinarith only [sq_nonneg (‖Real.exp s • x‖-‖m‖), mul_nonneg
        (sq_nonneg ‖m‖) (sq_nonneg ‖Real.exp s • x‖)]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg ‖u‖)).trans_eq (by ring)
  have hc : AEStronglyMeasurable (fun x => (g x:ℂ)) prior := hg.complex_ofReal.aestronglyMeasurable
  obtain hi := integrable_channelAbsolutePriorWeight_mul prior s z p ht hc
    (C := 2*‖u‖^2*(1+‖m‖^2)) (by positivity)
    (ae_of_all _ fun x => by rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]; exact hG x)
  have h := (integrable_channelAbsolutePriorNormalized_mul prior s z p hi).norm
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),g,rWeight] using h

private theorem integrable_rWeightSignal (s : ℝ) (z m : E) (p : EulerTiltParameter ι)
    (ht : 0 < ((Complex.exp p.1)^2).re) :
    Integrable (fun x => rWeight prior s z p x •
      realEuclideanComplexification (displacedSignal s m x)) prior := by
  let X (x : E) := Real.exp s • x
  let V := fun x => realEuclideanComplexification (displacedSignal s m x)
  have hX : Measurable X := by unfold X; fun_prop
  have hV : Measurable V :=
    realEuclideanComplexification.continuous.measurable.comp (measurable_displacedSignal s m)
  have hC (x : E) : ‖V x‖ ≤ (1+‖m‖)*(1+‖X x‖^2) := by
    change ‖realEuclideanComplexification (X x-m)‖ ≤ _
    rw [LinearIsometry.norm_map]
    have hx := sq_nonneg (‖X x‖-1)
    have hn := mul_nonneg (norm_nonneg m) (sq_nonneg ‖X x‖)
    exact (norm_sub_le _ _).trans (by nlinarith only [hx,hn])
  have hp : 0 < (channelAbsolutePriorCoefficients prior s z p).1.re := by
    change 0 < ((Complex.exp p.1)^2/2).re
    rw [show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    positivity
  have hi : Integrable (fun x => channelAbsolutePriorWeight prior s z p x • V x) prior :=
    (hasFDerivAt_priorGaussianIntegral (μ := prior) hX hV.aestronglyMeasurable
    (by positivity : 0 ≤ 1+‖m‖) (ae_of_all _ hC) hp).1
  have h := Integrable.smul ((partition prior (channelAbsolutePriorWeight prior s z p))⁻¹) hi
  change Integrable (fun x => (partition prior (channelAbsolutePriorWeight prior s z p))⁻¹ •
    (channelAbsolutePriorWeight prior s z p x • V x)) prior at h
  simpa only [normalizedDensity,div_eq_inv_mul,mul_smul,rWeight,V] using h

private theorem rWeightVectorMean (s : ℝ) (z m : E) (p : EulerTiltParameter ι)
    (ht : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    twoTiltVectorMean prior (displacedSignal s m) (rWeight prior s z p) =
      WithLp.toLp 2 (complexWeightedMean prior (rWeight prior s z p)
        (fun x => Real.exp s • x)) - realEuclideanComplexification m := by
  let Y (x : E) := Real.exp s • x
  let w := rWeight prior s z p
  let mk (f : E → E) := fun x => w x • realEuclideanComplexification (f x)
  have hi : Integrable (mk (displacedSignal s m)) prior := integrable_rWeightSignal prior s z m p ht
  have hY : Integrable (mk Y) prior := by
    simpa only [displacedSignal,sub_zero] using integrable_rWeightSignal prior s z (0:E) p ht
  have hW : Integrable w prior := integrable_rWeight prior s z p ht
  have hM : Integrable (mk (fun _ => m)) prior := hW.smul_const _
  have he : mk (displacedSignal s m) = mk Y-mk (fun _ => m) := by
    funext x
    simp only [mk,displacedSignal,Y,map_sub,smul_sub,Pi.sub_apply]
  have hN : (∫ x, w x ∂prior) = 1 := integral_normalizedDensity
    ((channelComplexTiltPartition_ne_zero_iff_absolute prior s z p).1 hZ)
  change (∫ x, mk (displacedSignal s m) x ∂prior) = _
  rw [he,show (∫ x, (mk Y-mk (fun _ => m)) x ∂prior) =
    (∫ x, mk Y x ∂prior)-(∫ x, mk (fun _ => m) x ∂prior) from integral_sub hY hM]
  congr 1
  · apply PiLp.ext
    intro i
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hY).symm
  · change (∫ x, w x • realEuclideanComplexification m ∂prior) = _
    rw [integral_smul_const,hN,one_smul]


private theorem weighted_endpoint_common_center_bound (s : ℝ) (z m : E)
    (p : EulerTiltParameter ι) {M L k : ℝ} (_hM : 0 ≤ M) (_hL : 0 ≤ L) (_hk : 0 ≤ k)
    (hr : MemLp (channelComplexTiltDensity prior s z p) 2 (Channel.posterior prior s z))
    (hMass : (∫ x, ‖channelComplexTiltDensity prior s z p x‖ ∂Channel.posterior prior s z) ≤ M)
    (hF : Real.sqrt (frobeniusSq (realWeightedSecondMoment (Channel.posterior prior s z)
      (fun x => ‖channelComplexTiltDensity prior s z p x‖)
      (Channel.posteriorFluctuation prior s z))) ≤ L)
    (hShift : ‖Channel.posteriorMean prior s z-m‖ ≤ k) (u : F) (hu : ‖u‖ ≤ 1) :
    (∫ x, ‖rWeight prior s z p x‖ *
      ‖complexBilinearRealDot u (displacedSignal s m x)‖^2 ∂prior) ≤ 2*L+2*M*k^2 := by
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let q (x : E) := ‖channelComplexTiltDensity prior s z p x‖
  let S := Channel.posteriorMean prior s z-m
  let g (x : E) := ‖complexBilinearRealDot u (U x)‖^2
  let G (x : E) := ‖complexBilinearRealDot u (displacedSignal s m x)‖^2
  rw [show (∫ x, ‖rWeight prior s z p x‖*G x ∂prior) = ∫ x, q x*G x ∂μ from
    integral_channelAbsolutePriorNorm_eq_posterior prior s z p G]
  have hU := measurable_channelComplexTilt_signal prior s z
  have hQ : Measurable q := by
    have hm := centeredLikelihood_measurable prior s z p
    have hh : Measurable (fun x => Complex.exp (centeredLikelihood prior s z p x) /
      (∫ y, Complex.exp (centeredLikelihood prior s z p y) ∂μ)) := by fun_prop
    change Measurable (fun x => ‖channelComplexTiltDensity prior s z p x‖)
    simp_rw [← centeredLikelihood_normalized]
    exact hh.norm
  have hUi : MemLp (fun x => ‖U x‖^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hU.norm.pow_const 2).aestronglyMeasurable).2
      (by simpa only [← pow_mul] using
        (Channel.memLp_posteriorFluctuation prior s z 4).integrable_norm_pow')
  have hQi : Integrable q μ := hr.norm.integrable (by norm_num)
  have hRad : Integrable (fun x => q x*‖U x‖^2) μ := hr.norm.integrable_mul hUi
  have hdot (X : E → E) (hX : Measurable X) :
      Measurable (fun x => ‖complexBilinearRealDot u (X x)‖^2) :=
    (measurable_dot u hX).norm.pow_const 2
  have hgi : Integrable (fun x => q x*g x) μ := by
    refine (hRad.const_mul (‖u‖^2)).mono'
      (hQ.mul (hdot U hU)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖q x*g x‖ ≤ ‖u‖^2*(q x*‖U x‖^2)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)),mul_left_comm]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_complexBilinearRealDot_le u (U x)) 2
    rw [mul_pow] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hPoint (x : E) : q x*G x ≤ 2*(q x*g x)+(2*k^2)*q x := by
    have hD : displacedSignal s m x = U x+S := by
      unfold displacedSignal U S Channel.posteriorFluctuation
      abel
    have hS : ‖complexBilinearRealDot u S‖ ≤ k :=
      (norm_complexBilinearRealDot_le u S).trans
        ((mul_le_mul_of_nonneg_right hu (norm_nonneg S)).trans_eq (one_mul _)
          |>.trans hShift)
    have hT : ‖complexBilinearRealDot u (displacedSignal s m x)‖ ≤
        ‖complexBilinearRealDot u (U x)‖+k := by
      rw [hD,dot_add_signal]
      exact (norm_add_le _ _).trans (add_le_add_right hS _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hT 2
    have hG : G x ≤ 2*g x+2*k^2 := by
      dsimp only [G,g]
      nlinarith only [hsq, sq_nonneg (‖complexBilinearRealDot u (U x)‖-k)]
    exact (mul_le_mul_of_nonneg_left hG (norm_nonneg _)).trans_eq (by ring)
  have hUpper : Integrable (fun x => 2*(q x*g x)+(2*k^2)*q x) μ :=
    (hgi.const_mul _).add (hQi.const_mul _)
  have hGi : Integrable (fun x => q x*G x) μ :=
    hUpper.mono' (hQ.mul (hdot _ (measurable_displacedSignal s m))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        exact hPoint x)
  have hDir : (∫ x, q x*g x ∂μ) ≤ L := by
    refine (integral_weighted_complexProjection_sq_le U hU q hQ (fun _ => norm_nonneg _) hRad u).trans ?_
    have hn : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
    exact (mul_le_mul hn hF (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (integral_mono hGi hUpper hPoint).trans ?_
  rw [integral_add (hgi.const_mul 2) (hQi.const_mul (2*k^2)),integral_const_mul,integral_const_mul]
  calc
    _ ≤ 2*L+(2*k^2)*M :=
      add_le_add (mul_le_mul_of_nonneg_left hDir (by norm_num))
        (mul_le_mul_of_nonneg_left hMass (by positivity))
    _ = _ := by ring


/-- The numerical data needed from each retained endpoint, with its actual
posterior and normalized complex tilt. -/
structure StartTiltBounds (s : ℝ) (z : E) (p : EulerTiltParameter ι) (M L : ℝ) : Prop where
  partition_ne_zero : channelComplexTiltPartition prior s z p ≠ 0
  density_memLp : MemLp (channelComplexTiltDensity prior s z p) 2 (Channel.posterior prior s z)
  absMass : (∫ x, ‖channelComplexTiltDensity prior s z p x‖ ∂Channel.posterior prior s z) ≤ M
  absFrobenius : Real.sqrt (frobeniusSq (realWeightedSecondMoment (Channel.posterior prior s z)
      (fun x => ‖channelComplexTiltDensity prior s z p x‖)
      (Channel.posteriorFluctuation prior s z))) ≤ L

private theorem dot_sub_signal_start (u : F) (x y : E) :
    complexBilinearRealDot u (x-y) =
      complexBilinearRealDot u x-complexBilinearRealDot u y := by
  simp only [complexBilinearRealDot,PiLp.sub_apply,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]

/-- Common-centered absolute-prior vector means satisfy the endpoint-only
comparison with the physical change of Gaussian linear coefficient. -/
theorem norm_absolutePriorMean_twoStart_le (s : ℝ) (t : ℂ) (z₀ z₁ : E) (Δ₀ Δ₁ : F)
    (ht : 0 < ((Complex.exp t)^2).re)
    {M L k : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (h₀ : StartTiltBounds prior s z₀ (t,Δ₀) M L)
    (h₁ : StartTiltBounds prior s z₁ (t,Δ₁) M L)
    (hShift : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k) :
    let m := Channel.posteriorMean prior s z₀
    let Y := displacedSignal s m
    let v := Complex.exp t • (channelComplexEulerPoint prior s z₁ (t,Δ₁)-
      channelComplexEulerPoint prior s z₀ (t,Δ₀))
    ‖twoTiltVectorMean prior Y (rWeight prior s z₁ (t,Δ₁))-
      twoTiltVectorMean prior Y (rWeight prior s z₀ (t,Δ₀))‖ ≤
      (2*M*(2*L+2*M*k^2))*‖v‖ := by
  dsimp only
  let p₀ : EulerTiltParameter ι := (t,Δ₀)
  let p₁ : EulerTiltParameter ι := (t,Δ₁)
  let m := Channel.posteriorMean prior s z₀
  let Y := displacedSignal s m
  let φ₀ (x : E) := priorGaussianForm (Real.exp s • x) (channelAbsolutePriorCoefficients prior s z₀ p₀)
  let φ₁ (x : E) := priorGaussianForm (Real.exp s • x) (channelAbsolutePriorCoefficients prior s z₁ p₁)
  let v := Complex.exp t • (channelComplexEulerPoint prior s z₁ p₁-channelComplexEulerPoint prior s z₀ p₀)
  let w₀ := rWeight prior s z₀ p₀
  let w₁ := rWeight prior s z₁ p₁
  let B := 2*L+2*M*k^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hφ (x : E) : φ₁ x-φ₀ x =
      complexBilinearRealDot v m+complexBilinearRealDot v (Y x) := by
    rw [show φ₁ x-φ₀ x = complexBilinearRealDot v (Real.exp s • x) from
      channelAbsolutePriorForm_sub prior s z₀ z₁ t Δ₀ Δ₁ (Real.exp s • x)]
    dsimp only [Y,displacedSignal]
    rw [dot_sub_signal_start]
    abel
  have hCompare := norm_twoTilt_vectorMean_sub_le prior Y φ₀ φ₁ (complexBilinearRealDot v m) v
    hφ hM hB
  have hEnd (z : E) (p : EulerTiltParameter ι) (hp : 0 < ((Complex.exp p.1)^2).re)
      (hb : StartTiltBounds prior s z p M L)
      (hm : ‖Channel.posteriorMean prior s z-m‖ ≤ k) :
      let w := rWeight prior s z p
      Integrable w prior ∧ (∫ x, w x ∂prior)=1 ∧ (∫ x, ‖w x‖ ∂prior) ≤ M ∧
        Integrable (fun x => w x • realEuclideanComplexification (Y x)) prior ∧
        ∀ u : F, ‖u‖ ≤ 1 →
          Integrable (fun x => ‖w x‖*‖complexBilinearRealDot u (Y x)‖^2) prior ∧
          (∫ x, ‖w x‖*‖complexBilinearRealDot u (Y x)‖^2 ∂prior) ≤ B := by
    dsimp only
    refine ⟨integrable_rWeight prior s z p hp, integral_normalizedDensity
      ((channelComplexTiltPartition_ne_zero_iff_absolute prior s z p).1 hb.partition_ne_zero),
      ?_,integrable_rWeightSignal prior s z m p hp,?_⟩
    · have he := integral_channelAbsolutePriorNorm_eq_posterior prior s z p (fun _ => 1)
      simp only [mul_one] at he
      exact he.trans_le hb.absMass
    · intro u hu
      exact ⟨integrable_rWeightProjectionSq prior s z m p hp u,
        weighted_endpoint_common_center_bound prior s z m p hM hL hk
          hb.density_memLp hb.absMass hb.absFrobenius hm u hu⟩
  have hQ : ‖twoTiltVectorMean prior Y w₁-twoTiltVectorMean prior Y w₀‖ ≤ (2*M*B)*‖v‖ := by
    apply hCompare
    intro w hw
    have hw' : w ∈ ({w₀,w₁} : Set (E → ℂ)) := hw
    rcases mem_insert_iff.mp hw' with eq | mem
    · subst w
      exact hEnd z₀ p₀ ht h₀ (by simpa only [m,sub_self,norm_zero] using hk)
    · have eq := mem_singleton_iff.mp mem
      subst w
      exact hEnd z₁ p₁ ht h₁ hShift
  exact hQ

/-- Actual two-start secant of the complex Euler-centered velocity. The
tilts need only meet the budgets at the two specified endpoints. -/
theorem norm_centeredVelocity_twoStart_le (s : ℝ) (t : ℂ) (z₀ z₁ : E) (Δ₀ Δ₁ : F)
    (ht : 0 < ((Complex.exp t)^2).re)
    {M L k : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (h₀ : StartTiltBounds prior s z₀ (t,Δ₀) M L)
    (h₁ : StartTiltBounds prior s z₁ (t,Δ₁) M L)
    (hShift : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k) :
    let v := Complex.exp t • (channelComplexEulerPoint prior s z₁ (t,Δ₁)-
      channelComplexEulerPoint prior s z₀ (t,Δ₀))
    ‖centeredVelocity prior s z₁ (t,Δ₁)-centeredVelocity prior s z₀ (t,Δ₀)‖ ≤
      Real.exp t.re * ((2*M*(2*L+2*M*k^2))*‖v‖ +
        ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖) := by
  dsimp only
  let p₀ : EulerTiltParameter ι := (t,Δ₀)
  let p₁ : EulerTiltParameter ι := (t,Δ₁)
  let m := Channel.posteriorMean prior s z₀
  let Y := displacedSignal s m
  let v := Complex.exp t • (channelComplexEulerPoint prior s z₁ p₁-channelComplexEulerPoint prior s z₀ p₀)
  let w₀ := rWeight prior s z₀ p₀
  let w₁ := rWeight prior s z₁ p₁
  let B := 2*L+2*M*k^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : ‖twoTiltVectorMean prior Y w₁-twoTiltVectorMean prior Y w₀‖ ≤
      (2*M*B)*‖v‖ :=
    norm_absolutePriorMean_twoStart_le prior s t z₀ z₁ Δ₀ Δ₁ ht hM hL hk h₀ h₁ hShift
  let q := realEuclideanComplexification (Channel.posteriorMean prior s z₁-m)
  have hform : ‖centeredVelocity prior s z₁ p₁-centeredVelocity prior s z₀ p₀‖ =
      Real.exp t.re*‖(twoTiltVectorMean prior Y w₁-twoTiltVectorMean prior Y w₀)-q‖ := by
    rw [centeredVelocity_eq_absolutePrior prior s z₁ p₁ ht h₁.partition_ne_zero,
      centeredVelocity_eq_absolutePrior prior s z₀ p₀ ht h₀.partition_ne_zero]
    try dsimp only
    rw [show (Complex.exp p₁.1) = Complex.exp t from rfl,
      show (Complex.exp p₀.1) = Complex.exp t from rfl,
      rWeightVectorMean prior s z₁ m p₁ ht h₁.partition_ne_zero,
      rWeightVectorMean prior s z₀ m p₀ ht h₀.partition_ne_zero,
      ← smul_sub,norm_smul,Complex.norm_exp]
    congr 2
    dsimp only [q,rWeight,m]
    rw [map_sub]
    abel
  -- Rewrite the vector formula before applying the dimension-free bound.
  have hn : ‖q‖ = ‖Channel.posteriorMean prior s z₁-m‖ :=
    realEuclideanComplexification.norm_map _
  have h := (norm_sub_le (twoTiltVectorMean prior Y w₁-twoTiltVectorMean prior Y w₀) q).trans
    (add_le_add hQ hn.le)
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg t.re)
  exact hform.trans_le hh



private theorem zeroTilt_density (s : ℝ) (z x : E) :
    channelComplexTiltDensity prior s z (0,0) x = 1 := by
  have he (y : E) : channelComplexTiltExponent prior s z (0,0) y = 0 := by
    simp [channelComplexTiltExponent,eulerTiltExponent,complexBilinearRealDot]
  simp [channelComplexTiltDensity,normalizedDensity,partition,he]

private theorem zeroTilt_partition (s : ℝ) (z : E) :
    channelComplexTiltPartition prior s z (0,0) = 1 := by
  have he (y : E) : channelComplexTiltExponent prior s z (0,0) y = 0 := by
    simp [channelComplexTiltExponent,eulerTiltExponent,complexBilinearRealDot]
  simp [channelComplexTiltPartition,he]

private theorem zeroTilt_startBounds (s : ℝ) (z : E) {L : ℝ}
    (hL : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L) :
    StartTiltBounds prior s z (0,0) 1 L := by
  constructor
  · rw [zeroTilt_partition]; exact one_ne_zero
  · rw [show channelComplexTiltDensity prior s z (0,0) = fun _ => 1 from
      funext (zeroTilt_density prior s z)]
    exact (memLp_const (1:ℂ) : MemLp (fun _ => (1:ℂ)) 2 (Channel.posterior prior s z))
  · simp [zeroTilt_density]
  · rw [channelCovarianceMatrix_eq_secondMomentMatrix] at hL
    have he : realWeightedSecondMoment (Channel.posterior prior s z)
        (fun x => ‖channelComplexTiltDensity prior s z (0,0) x‖)
        (Channel.posteriorFluctuation prior s z) =
        secondMomentMatrix (μ := Channel.posterior prior s z)
          (Channel.posteriorFluctuation prior s z) := by
      funext i j
      simp [realWeightedSecondMoment,secondMomentMatrix,zeroTilt_density]
    rw [he]
    exact hL

private theorem zeroTilt_centeredMean (s : ℝ) (z m : E) :
    twoTiltVectorMean prior (displacedSignal s m) (rWeight prior s z (0,0)) =
      realEuclideanComplexification (Channel.posteriorMean prior s z-m) := by
  let Y (x : E) := Real.exp s • x
  let μ := Channel.posterior prior s z
  have hi : Integrable Y μ := by
    have h := (Channel.memLp_posteriorFluctuation prior s z 2).integrable (by norm_num)
    convert h.add (integrable_const (Channel.posteriorMean prior s z)) using 1
    funext x
    simp [Y,Channel.posteriorFluctuation]
  have he : WithLp.toLp 2 (complexWeightedMean prior (rWeight prior s z (0,0)) Y) =
      realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    apply PiLp.ext
    intro i
    change (∫ x, rWeight prior s z (0,0) x * (Y x i:ℂ) ∂prior) =
      (Channel.posteriorMean prior s z i:ℂ)
    unfold rWeight
    rw [← channelComplexNormalizedMoment_eq_absolutePrior prior s z
      (fun x => (Y x i:ℂ)) (0,0)]
    simp only [zeroTilt_density,one_mul]
    have hcoord : Integrable (fun x => Y x i) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi
    rw [integral_complex_ofReal,Channel.posteriorMean_eq_integral]
    exact congrArg Complex.ofReal ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi)
  rw [rWeightVectorMean prior s z m (0,0) (by simp) (by rw [zeroTilt_partition]; exact one_ne_zero),
    he,map_sub]

/-- Real posterior mean secant from the covariance at the two endpoints
only. A close-mean assumption, not an intervening segment condition, is
what the predictor's near/far injectivity split uses. -/
theorem norm_posteriorMean_twoStart_le (s : ℝ) (z₀ z₁ : E)
    {L k : ℝ} (hL : 0 ≤ L) (hk : 0 ≤ k)
    (h₀ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₀)) ≤ L)
    (h₁ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₁)) ≤ L)
    (hm : ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k) :
    ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤
      (4*L+4*k^2)*‖z₁-z₀‖ := by
  have h := norm_absolutePriorMean_twoStart_le prior s 0 z₀ z₁ 0 0
    (by simp) (M := 1) (by norm_num) hL hk
    (zeroTilt_startBounds prior s z₀ h₀) (zeroTilt_startBounds prior s z₁ h₁) hm
  dsimp only at h
  rw [zeroTilt_centeredMean,zeroTilt_centeredMean] at h
  have hS (z : E) : channelComplexEulerPoint prior s z (0,0) =
      realEuclideanComplexification z := by simp [channelComplexEulerPoint]
  have hs : realEuclideanComplexification z₁-realEuclideanComplexification z₀ =
      realEuclideanComplexification (z₁-z₀) := (map_sub realEuclideanComplexification z₁ z₀).symm
  rw [hS,hS,hs] at h
  simp only [sub_self,LinearIsometry.norm_map,Complex.exp_zero,one_smul,mul_one] at h
  rw [show realEuclideanComplexification (0:E) = 0 from map_zero realEuclideanComplexification,
    sub_zero,LinearIsometry.norm_map] at h
  have he : 2*(2*L+2*k^2) = 4*L+4*k^2 := by ring
  rw [he] at h
  exact h



/-- The base posterior mean, evaluated in its actual Gaussian coefficients,
as a vector integral on the original prior. -/
theorem twoTiltVectorMean_zeroTilt (s : ℝ) (z : E) :
    twoTiltVectorMean prior (fun x : E => Real.exp s • x)
      (normalizedDensity prior (channelAbsolutePriorWeight prior s z (0,0))) =
      realEuclideanComplexification (Channel.posteriorMean prior s z) := by
  have he : displacedSignal s (0:E) = (fun x : E => Real.exp s • x) := by
    funext x
    simp [displacedSignal]
  simpa only [he,rWeight,map_zero,sub_zero] using zeroTilt_centeredMean prior s z (0:E)


theorem twoTiltVectorMean_absolutePrior (s : ℝ) (z : E) (p : EulerTiltParameter ι)
    (ht : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    twoTiltVectorMean prior (fun x : E => Real.exp s • x)
        (normalizedDensity prior (channelAbsolutePriorWeight prior s z p)) =
      WithLp.toLp 2 (complexWeightedMean prior
        (normalizedDensity prior (channelAbsolutePriorWeight prior s z p))
        (fun x => Real.exp s • x)) := by
  have he : displacedSignal s (0:E) = (fun x : E => Real.exp s • x) := by
    funext x
    simp [displacedSignal]
  simpa only [he,rWeight,map_zero,sub_zero] using
    rWeightVectorMean prior s z (0:E) p ht hZ

end SqrtDiffusion.Predictor.NovemberCausal
