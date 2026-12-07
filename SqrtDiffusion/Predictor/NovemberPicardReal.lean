import SqrtDiffusion.Predictor.NovemberPicardMomentCaps

/-! Exact real restriction of the complex Picard iteration and its limit. -/
noncomputable section
open Set MeasureTheory Filter SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def realCenteredPicardVelocity (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℝ)
    (Δ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Channel.posteriorMean prior (s+t) (channelEulerPoint prior s t z Δ) -
    Real.exp t • Channel.posteriorMean prior s z

def realCenteredPicardStep (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℝ → EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  t • ∫ r in (0:ℝ)..1, realCenteredPicardVelocity prior s z (r*t) (P (r*t))

def realCenteredPicardIterate (s : ℝ) (z : EuclideanSpace ℝ ι) : ℕ → ℝ → EuclideanSpace ℝ ι
  | 0 => fun _ => 0
  | n+1 => realCenteredPicardStep prior s z (realCenteredPicardIterate s z n)

omit [Fintype ι] in
private theorem ofReal_smul_complex (a : ℝ) (y : EuclideanSpace ℂ ι) :
    (a:ℂ) • y = a • y := by
  apply PiLp.ext
  intro j
  simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul]

theorem centeredPicardStep_eq_real (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (Q : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (hPQ : ∀ r ∈ uIcc (0:ℝ) 1,
      P (((r*t:ℝ):ℂ)) = realEuclideanComplexification (Q (r*t))) :
    centeredPicardStep prior s z P (t:ℂ) =
      realEuclideanComplexification (realCenteredPicardStep prior s z Q t) := by
  unfold centeredPicardStep realCenteredPicardStep
  rw [ofReal_smul_complex,map_smul]
  congr 1
  let f := fun r : ℝ => realCenteredPicardVelocity prior s z (r*t) (Q (r*t))
  have hf : (∫ r in (0:ℝ)..1, realEuclideanComplexification (f r)) =
      realEuclideanComplexification (∫ r in (0:ℝ)..1, f r) :=
    realEuclideanComplexification.intervalIntegral_comp_comm f
  change _ = realEuclideanComplexification (∫ r in (0:ℝ)..1, f r)
  rw [← hf]
  apply intervalIntegral.integral_congr
  intro r hr
  unfold centeredPicardIntegrand
  rw [← Complex.ofReal_mul]
  change centeredVelocity prior s z (((r*t:ℝ):ℂ),P (((r*t:ℝ):ℂ))) = _
  rw [hPQ r hr]
  exact centeredVelocity_real prior s (r*t) z (Q (r*t))

/-- Every finite iterate restricts exactly to the real recursion. -/
theorem centeredPicardIterate_eq_real (s : ℝ) (z : EuclideanSpace ℝ ι) (n : ℕ) (t : ℝ) :
    centeredPicardIterate prior s z n (t:ℂ) =
      realEuclideanComplexification (realCenteredPicardIterate prior s z n t) := by
  revert t
  induction n with
  | zero =>
    simp [centeredPicardIterate, realCenteredPicardIterate]
  | succ n ih =>
    intro t
    exact centeredPicardStep_eq_real prior s z _ _ t (fun r _ => ih (r*t))

/-- The limit at each real point is a genuine real vector, not merely a
complex approximation to one. -/
theorem centeredPicardLimit_mem_real_range (s : ℝ) (z : EuclideanSpace ℝ ι)
    {P : ℂ → EuclideanSpace ℂ ι} {T : Set ℂ}
    (hP : TendstoUniformlyOn (centeredPicardIterate prior s z) P atTop T)
    {t : ℝ} (ht : (t:ℂ) ∈ T) :
    P (t:ℂ) ∈ Set.range (realEuclideanComplexification (ι := ι)) := by
  have hclosed : IsClosed (Set.range (realEuclideanComplexification (ι := ι))) :=
    (realEuclideanComplexification (ι := ι)).isometry.isClosedEmbedding.isClosed_range
  apply hclosed.mem_of_tendsto (hP.tendsto_at ht)
  exact Filter.Eventually.of_forall fun n =>
    ⟨_,(centeredPicardIterate_eq_real prior s z n t).symm⟩


/-- Coordinate real part, as an actual real continuous linear map. -/
def picardRealPart : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i =>
      Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ))

theorem picardRealPart_complexification (u : EuclideanSpace ℝ ι) :
    picardRealPart (realEuclideanComplexification u) = u := by
  apply PiLp.ext
  intro j
  rfl

/-- The analytic limit gives a real solution of the manuscript's Euler-centered
ODE at each real time in the interior, with no discarded imaginary component. -/
theorem hasDerivAt_realPart_centeredPicardLimit (s : ℝ) (z : EuclideanSpace ℝ ι)
    {P : ℂ → EuclideanSpace ℂ ι} {T : Set ℂ}
    (hP : TendstoUniformlyOn (centeredPicardIterate prior s z) P atTop T)
    {t : ℝ} (ht : (t:ℂ) ∈ T)
    (hDer : HasDerivAt P (centeredVelocity prior s z ((t:ℂ),P (t:ℂ))) (t:ℂ)) :
    HasDerivAt (fun r : ℝ => picardRealPart (P (r:ℂ)))
      (realCenteredPicardVelocity prior s z t (picardRealPart (P (t:ℂ)))) t := by
  obtain ⟨v,hv⟩ := centeredPicardLimit_mem_real_range prior s z hP ht
  have hOfReal : HasDerivAt (fun r : ℝ => (r:ℂ)) (1:ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have hh := hDer.scomp t hOfReal
  rw [one_smul] at hh
  have hInner : HasDerivAt (fun r : ℝ => P (r:ℂ))
      (centeredVelocity prior s z ((t:ℂ),P (t:ℂ))) t := hh
  have hReal := (picardRealPart (ι := ι)).hasFDerivAt.comp_hasDerivAt t hInner
  have hV : centeredVelocity prior s z ((t:ℂ),P (t:ℂ)) =
      realEuclideanComplexification (realCenteredPicardVelocity prior s z t v) := by
    rw [← hv]
    exact centeredVelocity_real prior s t z v
  rw [hV,picardRealPart_complexification] at hReal
  rw [← hv,picardRealPart_complexification]
  exact hReal

end SqrtDiffusion.Predictor.NovemberCausal
