import SqrtDiffusion.Predictor.NovemberCompactParametric
import SqrtDiffusion.Predictor.NovemberJointVelocity
import SqrtDiffusion.Predictor.NovemberPicardSpatialIntegral

/-! Rectangular neighborhoods and exact start derivatives of the finite
retained iteration, without imposing differentiability as an input. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Finite Picard iterates extend C¹ jointly in real start and complex time
treated as two real coordinates, up to the next not-yet-tested input.
Nonzero partitions are required only on the retained fiber. -/
theorem contDiffAt_centeredPicardIterate_joint (s : ℝ) (z : E)
    (T : Set ℂ) (N : ℕ)
    (hRad : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hDamp : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re)
    (hPart : ∀ j < N, ∀ t ∈ T,
      channelComplexTiltPartition prior s z (t,centeredPicardIterate prior s z j t) ≠ 0) :
    ∀ j ≤ N, ∀ t ∈ T, ContDiffAt ℝ 1
      (fun x : E × ℂ => centeredPicardIterate prior s x.1 j x.2) (z,t) := by
  intro j
  induction j with
  | zero =>
    intro _ t _
    exact contDiffAt_const
  | succ j ih =>
    intro hj t ht
    have hj' : j < N := by omega
    let g (q : (E × ℂ) × ℝ) := centeredPicardIntegrand prior s q.1.1
      (centeredPicardIterate prior s q.1.1 j) q.1.2 q.2
    have hG (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 g ((z,t),r) := by
      let u (q : (E × ℂ) × ℝ) : ℂ := (q.2:ℂ)*q.1.2
      let a (q : (E × ℂ) × ℝ) := (q.1.1,u q)
      have hcast : ContDiffAt ℝ 1 (fun q : (E × ℂ) × ℝ => (q.2:ℂ)) ((z,t),r) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ((z,t),r) contDiffAt_snd
      have hu : ContDiffAt ℝ 1 u ((z,t),r) := hcast.mul (contDiffAt_snd.comp _ contDiffAt_fst)
      have hfst : ContDiffAt ℝ 1 (fun q : (E × ℂ) × ℝ => q.1.1) ((z,t),r) :=
        contDiffAt_fst.comp _ contDiffAt_fst
      have ha : ContDiffAt ℝ 1 a ((z,t),r) := hfst.prodMk hu
      have hU : u ((z,t),r) ∈ T := hRad t ht r hr
      have hP := (ih (by omega) (u ((z,t),r)) hU).comp ((z,t),r) ha
      let b (q : (E × ℂ) × ℝ) : E × EulerTiltParameter ι :=
        (q.1.1,(u q,centeredPicardIterate prior s q.1.1 j (u q)))
      have hp : ContDiffAt ℝ 1 (fun q : (E × ℂ) × ℝ =>
          centeredPicardIterate prior s q.1.1 j (u q)) ((z,t),r) := hP
      have hb : ContDiffAt ℝ 1 b ((z,t),r) := hfst.prodMk (hu.prodMk hp)
      let V (x : E × EulerTiltParameter ι) := centeredVelocity prior s x.1 x.2
      have hV : ContDiffAt ℝ 1 V (b ((z,t),r)) :=
        contDiffAt_centeredVelocity_joint prior s z (b ((z,t),r)).2
          (hDamp _ hU) (hPart j hj' _ hU)
      change ContDiffAt ℝ 1 (V ∘ b) ((z,t),r)
      exact hV.comp ((z,t),r) hb
    have hI := contDiffAt_compact_parametricIntegral g (z,t) hG
    have hS : ContDiffAt ℝ 1 (fun x : E × ℂ => x.2 • ∫ r in (0:ℝ)..1, g (x,r)) (z,t) :=
      contDiffAt_snd.smul hI
    exact hS

/-- Joint local C¹ supplies the bounded derivative-integrand patch
needed for the dimension-free differentiation formula. -/
theorem picardSpatialDominated_of_retained_partitions (s : ℝ) (z : E)
    (T : Set ℂ) (N : ℕ)
    (hRad : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hDamp : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re)
    (hPart : ∀ j < N, ∀ t ∈ T,
      channelComplexTiltPartition prior s z (t,centeredPicardIterate prior s z j t) ≠ 0)
    (j : ℕ) (hj : j < N) (t : ℂ) (ht : t ∈ T) :
    PicardSpatialDominated prior s t z (fun x => centeredPicardIterate prior s x j) := by
  let P := fun x => centeredPicardIterate prior s x j
  let g (q : E × ℝ) := centeredPicardIntegrand prior s q.1 (P q.1) t q.2
  have hG (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 g (z,r) := by
    let u (q : E × ℝ) : ℂ := (q.2:ℂ)*t
    let a (q : E × ℝ) := (q.1,u q)
    have hcast : ContDiffAt ℝ 1 (fun q : E × ℝ => (q.2:ℂ)) (z,r) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (z,r) contDiffAt_snd
    have hu : ContDiffAt ℝ 1 u (z,r) := hcast.mul contDiffAt_const
    have ha : ContDiffAt ℝ 1 a (z,r) := contDiffAt_fst.prodMk hu
    have hU : u (z,r) ∈ T := hRad t ht r hr
    have hP := (contDiffAt_centeredPicardIterate_joint prior s z T N hRad hDamp hPart
      j (by omega) (u (z,r)) hU).comp (z,r) ha
    let b (q : E × ℝ) : E × EulerTiltParameter ι := (q.1,(u q,P q.1 (u q)))
    have hp : ContDiffAt ℝ 1 (fun q : E × ℝ => P q.1 (u q)) (z,r) := hP
    have hb : ContDiffAt ℝ 1 b (z,r) := contDiffAt_fst.prodMk (hu.prodMk hp)
    let V (x : E × EulerTiltParameter ι) := centeredVelocity prior s x.1 x.2
    have hV : ContDiffAt ℝ 1 V (b (z,r)) :=
      contDiffAt_centeredVelocity_joint prior s z (b (z,r)).2
        (hDamp _ hU) (hPart j hj _ hU)
    change ContDiffAt ℝ 1 (V ∘ b) (z,r)
    exact hV.comp (z,r) hb
  obtain ⟨U,hU,hz,hg,hJ,hDer⟩ := compactParametric_derivative_tube g z hG
  refine PicardSpatialDominated_of_continuous_derivative prior s t z P
    (fun x r => compactParametricPartial g (x,r)) U (hU.mem_nhds hz) ?_ hJ hDer
  intro x hx
  exact hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hx,hr⟩)


/-- The source-scale Frobenius derivative bound for finite Picard iterates.
Unlike the differentiation-under-the-integral intermediate theorem, this
requires no auxiliary local extension or dominated derivative premise. -/
theorem centeredPicardIterate_spatial_derivative_of_caps (s : ℝ) (z : E)
    (hp : MemLp id 2 prior) {H B F₀ e α : ℝ} (hB : 0 ≤ B)
    (hF₀ : 0 ≤ F₀) (he : 0 ≤ e) (hα : 0 ≤ α)
    (hCov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F₀)
    (T : Set ℂ) (N : ℕ)
    (hRad : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hT : ∀ t ∈ T, ‖t‖ ≤ H ∧ 0 < ((Complex.exp t)^2).re ∧
      ‖Complex.exp t‖ ≤ e ∧ ‖Complex.exp t-1‖ ≤ α)
    (hCaps : ∀ j < N, ∀ t ∈ T, let Δ := centeredPicardIterate prior s z j t
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B)
    (hSmall : B*H ≤ 1/2) :
    let C := B*(1+α*F₀)+e*F₀
    ∀ j ≤ N, ∀ t ∈ T,
      DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x j t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x j t) z) ≤ 2*C*‖t‖ :=
  centeredPicardIterate_spatial_derivative_le prior s z hp hB hF₀ he hα hCov T N hRad hT hCaps
    (picardSpatialDominated_of_retained_partitions prior s z T N hRad
      (fun t ht => (hT t ht).2.1) (fun j hj t ht => (hCaps j hj t ht).1)) hSmall

end SqrtDiffusion.Predictor.NovemberCausal
