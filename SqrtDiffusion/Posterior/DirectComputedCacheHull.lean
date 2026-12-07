import SqrtDiffusion.Posterior.HullNaturalParameterActual

/-! Direct integrated hull with an arbitrary computed cache.
Source: 2026-10-15 23:22 UTC main_upper_v2 packet, computed-neighborhood.
Only algebra is claimed: no cache accuracy, posterior bounds or acceptance theorem.
The coefficient array is the direct field coefficient array, indexed by J × J.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

def directComputedAuxPoint (J : ℕ) (h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) : EuclideanSpace ℝ ι :=
  z + (Real.exp (3*h)-1) • mhat +
    (hullAuxSign k.2 * (((J*J:ℕ):ℝ) * (h*Cstar*ρ^(k.1.2:ℕ)))) • d k.1.1 k.1.2

def directComputedDisplacement (J : ℕ) (s h : ℝ) (q : Fin J)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (δ : EuclideanSpace ℝ ι)
    (u : ℂ) : EuclideanSpace ℂ ι :=
  hullDisplacement J s h q d u +
    (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification δ

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem directComputedAuxPoint_exact (J : ℕ) (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) :
    directComputedAuxPoint J h Cstar ρ z (Channel.posteriorMean prior s z) d =
      hullAuxPoint prior J s h Cstar ρ z d := rfl

theorem directComputedAuxPoint_displacement (J : ℕ) (s h Cstar ρ : ℝ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) :
    channelPosteriorPairDisplacement prior s (s+3*h) z
      (directComputedAuxPoint J h Cstar ρ z mhat d k) =
    channelPosteriorPairDisplacement prior s (s+3*h) z
      (hullAuxPoint prior J s h Cstar ρ z d k) +
      (Real.exp (3*h)-1) • (mhat-Channel.posteriorMean prior s z) := by
  unfold channelPosteriorPairDisplacement directComputedAuxPoint hullAuxPoint
  have e : s+3*h-s=3*h := by ring
  rw [e]
  module

/-- Adding the computed-cache base shift, with the reference posterior unchanged. -/
theorem directComputed_exponent_shift (s : ℝ) (z δ : EuclideanSpace ℝ ι)
    (τ : ℂ) (D : EuclideanSpace ℂ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z
      (τ,D+(Complex.exp τ-1) • realEuclideanComplexification δ) y =
    channelComplexTiltExponent prior s z (τ,D) y +
      (Complex.exp τ*(Complex.exp τ-1)) *
        (⟪δ,Channel.posteriorFluctuation prior s z y⟫:ℂ) := by
  unfold channelComplexTiltExponent eulerTiltExponent
  rw [complexBilinearRealDot_add,complexBilinearRealDot_smul,
    complexBilinearRealDot_complexification]
  ring

theorem directComputed_aux_exponent (J : ℕ) (s h Cstar ρ : ℝ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (k : HullIndex J) (y : EuclideanSpace ℝ ι) :
    ((trajTestedExponent prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) k y : ℝ):ℂ) =
    ((trajTestedExponent prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar ρ z d) k y : ℝ):ℂ) +
      (Complex.exp ((3*h:ℝ):ℂ)*(Complex.exp ((3*h:ℝ):ℂ)-1)) *
        (⟪mhat-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫:ℂ) := by
  unfold trajTestedExponent channelTestedExponent
  rw [←channelComplexTiltExponent_real,←channelComplexTiltExponent_real]
  unfold channelComplexRealParameter
  simp only [hullTestedTime]
  rw [directComputedAuxPoint_displacement prior]
  rw [map_add,map_smul]
  have e : s+3*h-s=3*h := by ring
  rw [e]
  rw [←Complex.coe_smul]
  simpa only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_one] using
    directComputed_exponent_shift prior s z (mhat-Channel.posteriorMean prior s z)
      ((3*h:ℝ):ℂ)
      (realEuclideanComplexification (channelPosteriorPairDisplacement prior s (s+3*h) z
        (hullAuxPoint prior J s h Cstar ρ z d k))) y

/-- Exact direct integrated computed-cache exponent identity; no accuracy assumption. -/
theorem directComputed_exponent_representation {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ}
    (hh : 0<h) {Cstar ρ : ℝ} (hC : 0<Cstar) (hρ : 0<ρ) (q : Fin J) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) (z mhat : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z
      (u-(s:ℂ),directComputedDisplacement J s h q d (mhat-Channel.posteriorMean prior s z) u) y =
      ∑ k : HullIndex J, hullWeightsAt J s h Cstar ρ q u k *
        ((trajTestedExponent prior s z (hullTestedTime s h)
          (directComputedAuxPoint J h Cstar ρ z mhat d) k y : ℝ):ℂ) +
      Predictor.hullEulerOffset s h u *
        (⟪z-mhat,Channel.posteriorFluctuation prior s z y⟫:ℂ) := by
  unfold directComputedDisplacement
  rw [directComputed_exponent_shift,
    hull_exponent_representation prior hJ s hh hC hρ q u hς z d y]
  simp only [directComputed_aux_exponent prior,mul_add,Finset.sum_add_distrib]
  rw [←Finset.sum_mul,sum_hullWeightsAt_eq_total hJ]
  have hquad := Predictor.hullTotalWeight_mul_sub_one (s:=s) hh u
  have hlin := Predictor.hullTotalWeight_add_offset (s:=s) hh u
  have hr : (⟪z-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫:ℂ) =
      (⟪z-mhat,Channel.posteriorFluctuation prior s z y⟫:ℂ) +
      (⟪mhat-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫:ℂ) := by
    rw [←Complex.ofReal_add,←inner_add_left]
    congr 2
    abel
  rw [hr]
  simp only [Predictor.hullLookAhead,Predictor.hullScale] at hquad hlin
  linear_combination
    -(⟪mhat-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫:ℂ) * hquad +
    (⟪mhat-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫:ℂ) * hlin

/-- Literal complex point with the computed cache and direct integrated coefficients. -/
def directComputedPoint (J : ℕ) (s h : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J) (u : ℂ) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification z +
    (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification mhat +
    hullDisplacement J s h q d u

/-- The complex displacement is from the exact Euler base, not a changed base posterior. -/
theorem directComputedPoint_eq_base_add_displacement (J : ℕ) (s h : ℝ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (q : Fin J) (u : ℂ) :
    directComputedPoint J s h z mhat d q u =
      realEuclideanComplexification z +
        (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification (Channel.posteriorMean prior s z) +
        directComputedDisplacement J s h q d (mhat-Channel.posteriorMean prior s z) u := by
  unfold directComputedPoint directComputedDisplacement
  rw [map_sub]
  module

omit prior in
/-- Specializing coefficients to the actual sampled update gives its literal real curve. -/
theorem directComputedPoint_of_update {N : ℕ} (hN : 0<N) (s : ℝ) {h : ℝ} (hh : 0<h)
    (z mhat : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (previous : ℝ → EuclideanSpace ℝ ι) (q : Fin (N+1)) {t : ℝ}
    (ht : t ∈ Set.Icc (Predictor.directCoarseEndpoint (N+1) s h q.castSucc)
      (Predictor.directCoarseEndpoint (N+1) s h q.succ)) :
    directComputedPoint (N+1) s h z mhat
      (fun j => Predictor.lobattoChebyshevCoefficient N
        (Predictor.directCoarseSamples (by omega : 2≤N+1) s h mhat F previous j)) q (t:ℂ) =
      realEuclideanComplexification
        (Predictor.directCoarseUpdate (by omega : 2≤N+1) s h z mhat F previous t) := by
  rw [directCoarseUpdate_eq_euler_add_hull hN s hh z mhat F previous q ht]
  unfold directComputedPoint
  rw [hullDisplacement_real]
  simp only [Predictor.directEulerCurve,map_add,map_smul,
    ←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,Complex.coe_smul]
  rfl

end SqrtDiffusion.Posterior
