import SqrtDiffusion.Corrector.NovemberWeightedResidualMoment

/-! At unit dissipation all reference sections probe the single start posterior.
The velocity is arbitrary; the stored causal predictor needs no extra regularity. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A single start certificate, rather than an a.e. velocity or intermediate
posterior hypothesis, controls every Gaussian physical section. -/
theorem computedResidual_section_moment_eta_one
    (prior : Measure E) [IsProbabilityMeasure prior] (s h p c K R L A B Cclip : ℝ)
    (hh : h ≤ 1) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpar : p*h*L ≤ 1) (hcut : 8*K/c ≤ R^2)
    (hsmall : (2*Real.exp 2)*h*p*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B) ≤ Cclip)
    (point vel : ℝ → E) (cache z : E) (hpoint : point 0 = z)
    (hanchor : ‖cache-Channel.posteriorMean prior s z‖ ≤ R)
    (hExp : Integrable (fun y => Real.exp (c*‖Channel.posteriorFluctuation prior s z y‖^2))
      (Channel.posterior prior s z))
    (hExpBd : (∫ y, Real.exp (c*‖Channel.posteriorFluctuation prior s z y‖^2)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    (hCov : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ A*L)
    (hCtr : ‖Channel.posteriorMean prior s z - cache‖ ≤ B*Real.sqrt L) :
    ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag 1 t
      MemLp (referenceResidual prior s 1 t (point v) cache (vel v)) (ENNReal.ofReal p) (stdGaussian E) ∧
      lpNorm (referenceResidual prior s 1 t (point v) cache (vel v)) (ENNReal.ofReal p)
        (stdGaussian E) ≤ (Cclip*Real.sqrt L)/16 := by
  have H := computedResidual_section_moment_weighted prior s 1 h p c K R L A B 0 Cclip
    zero_lt_one le_rfl hh hp hc hK hR hL hA hB hpar hcut
    (by simpa only [mul_one] using hsmall) (by simpa only [add_zero] using hClip)
    point vel cache
  suffices Hreg : ∀ᵐ t ∂volume.restrict (Icc 0 h), 0 < t ∧ t ≤ h by
    apply (by simpa only [one_mul] using H)
    filter_upwards [Hreg] with t ht
    simp only [lag,sub_self,zero_mul,add_zero,Real.exp_zero,one_smul,hpoint,le_refl,and_true]
    exact ⟨ht.1,ht.2,hanchor,hExp,hExpBd,hCov,hCtr⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
    ae_restrict_of_ae (s := Icc 0 h) (Measure.ae_ne (volume : Measure ℝ) 0)] with t ht ht0
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩

omit [Fintype ι] in
private theorem guideRowStart (clock : ℕ → ℝ) (cell : ℕ → ℝ → E)
    (initial : E) (h0 : ∀ j, 0 ≤ clock j) (N : ℕ) :
    glue clock cell initial N 0 = initial := by
  induction N with
  | zero => rfl
  | succ i ih => simpa only [glue,h0 i,ite_true] using ih

/-- Direct specialization to the actual glued predictor row at the radius
appearing in its implementation. No assumption on the nodal oracle is used. -/
theorem computedRow_moment_eta_one
    (prior : Measure E) [IsProbabilityMeasure prior] (s h p c K R L A B Cclip Rrow : ℝ)
    (hh : h ≤ 1) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpar : p*h*L ≤ 1) (hcut : 8*K/c ≤ R^2)
    (hsmall : (2*Real.exp 2)*h*p*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B) ≤ Cclip) (hrow : Cclip*Real.sqrt L ≤ Rrow)
    {r : ℕ} (m : NodalMesh r) (w : CellWeights m) (z cache : E) (node : ℕ → E → E)
    (mzero : m.time 0 = 0) (mstep : ∀ j, m.time j < m.time (j+1)) (N : ℕ)
    (hanchor : ‖cache-Channel.posteriorMean prior s z‖ ≤ R)
    (hExp : Integrable (fun y => Real.exp (c*‖Channel.posteriorFluctuation prior s z y‖^2))
      (Channel.posterior prior s z))
    (hExpBd : (∫ y, Real.exp (c*‖Channel.posteriorFluctuation prior s z y‖^2)
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    (hCov : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ A*L)
    (hCtr : ‖Channel.posteriorMean prior s z-cache‖ ≤ B*Real.sqrt L) :
    ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag 1 t
      let y := glue m.time (causalPoint m w z cache node) z N v
      let vel := glue m.time (causalVelocity m w z cache node) 0 N v
      MemLp (referenceResidual prior s 1 t y cache vel) (ENNReal.ofReal p) (stdGaussian E) ∧
      lpNorm (referenceResidual prior s 1 t y cache vel) (ENNReal.ofReal p) (stdGaussian E) ≤ Rrow/16 := by
  have hclock (j : ℕ) : 0 ≤ m.time j :=
    mzero ▸ (strictMono_nat_of_lt_succ mstep).monotone (Nat.zero_le j)
  have H := computedResidual_section_moment_eta_one prior s h p c K R L A B Cclip
    hh hp hc hK hR hL hA hB hpar hcut hsmall hClip
    (glue m.time (causalPoint m w z cache node) z N)
    (glue m.time (causalVelocity m w z cache node) 0 N) cache z
    (guideRowStart _ _ _ hclock _) hanchor hExp hExpBd hCov hCtr
  filter_upwards [H] with t ht
  exact ⟨ht.1,ht.2.trans (by linarith only [hrow])⟩

end SqrtDiffusion.Corrector.November
