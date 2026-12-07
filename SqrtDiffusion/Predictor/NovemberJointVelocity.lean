import SqrtDiffusion.Predictor.NovemberTwoStartVelocity
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! The actual velocity is jointly C¹ in start, complex time and
displacement on the positive-damping, nonzero-partition domain. -/
noncomputable section
open MeasureTheory Filter SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
local notation "P" => EulerTiltParameter ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def priorPointWeight (s : ℝ) (q : P) (x : E) : ℂ :=
  Complex.exp (priorGaussianForm (Real.exp s • x) q)

def priorPointPartition (s : ℝ) (q : P) : ℂ := partition prior (priorPointWeight s q)

def priorPointMean (s : ℝ) (q : P) : CF :=
  twoTiltVectorMean prior (fun x : E => Real.exp s • x)
    (normalizedDensity prior (priorPointWeight s q))

theorem differentiableAt_priorPointPartition (s : ℝ) {q : P} (hq : 0 < q.1.re) :
    DifferentiableAt ℂ (priorPointPartition prior s) q := by
  have hX : Measurable (fun x : E => Real.exp s • x) := by fun_prop
  have h := hasFDerivAt_priorGaussianIntegral (μ := prior) hX
    (V := fun _ : E => (1:ℂ)) aestronglyMeasurable_const (C := 1) (by norm_num)
    (ae_of_all _ fun _ => by simp) hq
  have he : (fun u : P => ∫ x : E, Complex.exp
      (priorGaussianForm (Real.exp s • x) u) • (1:ℂ) ∂prior) = priorPointPartition prior s := by
    funext u
    simp only [priorPointPartition,priorPointWeight,partition,smul_eq_mul,mul_one]
  have hh := h.2.2
  change HasFDerivAt (fun u : P => ∫ x : E, Complex.exp
    (priorGaussianForm (Real.exp s • x) u) • (1:ℂ) ∂prior) _ q at hh
  rw [he] at hh
  exact hh.differentiableAt

theorem contDiffAt_priorPointMean (s : ℝ) {q : P} (hq : 0 < q.1.re)
    (hZ : priorPointPartition prior s q ≠ 0) :
    ContDiffAt ℝ 1 (priorPointMean prior s) q := by
  let Y (x : E) := Real.exp s • x
  let Q (x : E) := realEuclideanComplexification (Y x)
  let N (a : P) := ∫ x, priorPointWeight s a x • Q x ∂prior
  have hY : Measurable Y := by unfold Y; fun_prop
  have hQ : Measurable Q :=
    realEuclideanComplexification.continuous.measurable.comp hY
  have hC (x : E) : ‖Q x‖ ≤ 1*(1+‖Y x‖^2) := by
    rw [show ‖Q x‖ = ‖Y x‖ from LinearIsometry.norm_map _ _]
    nlinarith only [sq_nonneg (‖Y x‖-1)]
  have hn : ContDiffAt ℝ 1 N q :=
    contDiffAt_priorGaussianIntegral_real (μ := prior) hY hQ.aestronglyMeasurable
      (show (0:ℝ)≤1 by norm_num) (ae_of_all _ hC) hq
  have hP : ContDiffAt ℝ 1 (priorPointPartition prior s) q := by
    have hh := contDiffAt_priorGaussianIntegral_real (μ := prior) hY
      (V := fun _ : E => (1:ℂ)) aestronglyMeasurable_const (C := 1) (by norm_num)
      (ae_of_all _ fun _ => by simp) hq
    have he : (fun u : P => ∫ x : E, Complex.exp
      (priorGaussianForm (Y x) u) • (1:ℂ) ∂prior) = priorPointPartition prior s := by
      funext u
      simp only [Y,priorPointPartition,priorPointWeight,partition,smul_eq_mul,mul_one]
    rw [he] at hh
    exact hh
  have hfun : priorPointMean prior s = fun a => (priorPointPartition prior s a)⁻¹ • N a := by
    funext a
    unfold priorPointMean twoTiltVectorMean normalizedDensity
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [div_eq_inv_mul,mul_smul]
    rfl
  rw [hfun]
  exact (hP.inv hZ).smul hn

def priorPointDomain (s : ℝ) : Set P :=
  {q | 0 < q.1.re ∧ priorPointPartition prior s q ≠ 0}

theorem isOpen_priorPointDomain (s : ℝ) :
    IsOpen (priorPointDomain prior s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hq₀ : 0 < q.1.re := hq.1
  have hqZ : priorPointPartition prior s q ≠ 0 := hq.2
  have hA : ∀ᶠ a in 𝓝 q, 0 < a.1.re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds hq₀
  exact hA.and ((differentiableAt_priorPointPartition prior s hq₀).continuousAt.eventually_ne hqZ)

private theorem priorPointMean_actualTilt (s : ℝ) (z : E) (p : P) :
    priorPointMean prior s (channelAbsolutePriorCoefficients prior s z p) =
      twoTiltVectorMean prior (fun x : E => Real.exp s • x)
        (normalizedDensity prior (channelAbsolutePriorWeight prior s z p)) := rfl

theorem contDiffAt_complexifiedPosteriorMean (s : ℝ) (z : E) :
    ContDiffAt ℝ 1 (fun x => realEuclideanComplexification (Channel.posteriorMean prior s x)) z := by
  let g (x : E) : P := (1/2,realEuclideanComplexification x)
  have hg : ContDiffAt ℝ 1 g z := by unfold g; fun_prop
  have hq (x : E) : channelAbsolutePriorCoefficients prior s x (0,0) = g x := by
    simp [g,channelAbsolutePriorCoefficients,channelComplexEulerPoint]
  have hz : channelComplexTiltPartition prior s z (0,0) ≠ 0 := by
    simp [channelComplexTiltPartition,channelComplexTiltExponent,eulerTiltExponent,complexBilinearRealDot]
  have hD : g z ∈ priorPointDomain prior s := by
    refine ⟨by change (0:ℝ)<((1/2:ℂ).re); norm_num [Complex.div_re],?_⟩
    rw [← hq]
    exact (channelComplexTiltPartition_ne_zero_iff_absolute prior s z (0,0)).1 hz
  have hM : ContDiffAt ℝ 1 (priorPointMean prior s) (g z) :=
    contDiffAt_priorPointMean prior s hD.1 hD.2
  have hF : (fun x => realEuclideanComplexification (Channel.posteriorMean prior s x)) =
      priorPointMean prior s ∘ g := by
    funext x
    rw [Function.comp_apply,← hq,priorPointMean_actualTilt,twoTiltVectorMean_zeroTilt]
  rw [hF]
  exact hM.comp z hg


theorem contDiffAt_channelAbsolutePriorCoefficients (s : ℝ) (z : E) (p : P) :
    ContDiffAt ℝ 1 (fun x : E × P => channelAbsolutePriorCoefficients prior s x.1 x.2) (z,p) := by
  have hMean := (contDiffAt_complexifiedPosteriorMean prior s z).comp (z,p) contDiffAt_fst
  unfold channelAbsolutePriorCoefficients channelComplexEulerPoint
  fun_prop

/-- The real start enters jointly with complex time and displacement on
the true open nonvanishing region, even for a finite prior without a
prior moment assumption. -/
theorem contDiffAt_centeredVelocity_joint (s : ℝ) (z : E) (p : P)
    (ht : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    ContDiffAt ℝ 1 (fun x : E × P => centeredVelocity prior s x.1 x.2) (z,p) := by
  let A (x : E × P) := channelAbsolutePriorCoefficients prior s x.1 x.2
  have hA : ContDiffAt ℝ 1 A (z,p) := contDiffAt_channelAbsolutePriorCoefficients prior s z p
  have hD : A (z,p) ∈ priorPointDomain prior s := by
    refine ⟨?_,(channelComplexTiltPartition_ne_zero_iff_absolute prior s z p).1 hZ⟩
    change 0 < ((Complex.exp p.1)^2/2).re
    rw [show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    positivity
  have hMd : ContDiffAt ℝ 1 (priorPointMean prior s) (A (z,p)) :=
    contDiffAt_priorPointMean prior s hD.1 hD.2
  have hM := (contDiffAt_complexifiedPosteriorMean prior s z).comp (z,p) contDiffAt_fst
  have hNear : ∀ᶠ x in 𝓝 (z,p), A x ∈ priorPointDomain prior s :=
    hA.continuousAt (IsOpen.mem_nhds (isOpen_priorPointDomain prior s) hD)
  have hV : ContDiffAt ℝ 1
      (fun x : E × P => Complex.exp x.2.1 • (priorPointMean prior s (A x) -
        realEuclideanComplexification (Channel.posteriorMean prior s x.1))) (z,p) := by
    have hm := hMd.comp (z,p) hA
    fun_prop
  refine hV.congr_of_eventuallyEq ?_
  filter_upwards [hNear] with x hx
  have hp : 0 < ((Complex.exp x.2.1)^2).re := by
    have hp' : 0 < ((Complex.exp x.2.1)^2/2).re := hx.1
    rw [show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re] at hp'
    linarith
  have hZx : channelComplexTiltPartition prior s x.1 x.2 ≠ 0 :=
    (channelComplexTiltPartition_ne_zero_iff_absolute prior s x.1 x.2).2 hx.2
  rw [centeredVelocity_eq_absolutePrior prior s x.1 x.2 hp hZx]
  dsimp only [A]
  rw [priorPointMean_actualTilt,twoTiltVectorMean_absolutePrior prior s x.1 x.2 hp hZx]

end SqrtDiffusion.Predictor.NovemberCausal
