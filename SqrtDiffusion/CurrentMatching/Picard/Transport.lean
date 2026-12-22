import SqrtDiffusion.CurrentMatching.Picard.TransportScalars
import SqrtDiffusion.Predictor.NovemberSignedUniformMargins

/-! The actual deterministic-time integral on the kappa-2 pre-test set.
No test on the current iterate is assumed, including at index zero. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def retainedSet (P : Parameters) (s : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ ι) :=
  picardRetainedStart prior (initialSet prior s P.D 128 P.L) s P.h P.γ P.τ P.p P.κ k

theorem retainedSet_previous (P : Parameters) (s : ℝ) (k : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z∈retainedSet prior P s k) :
    z∈initialSet prior s P.D 128 P.L ∧ PreviousTests prior P s z k := by
  have H:=(picardRetainedStart_mem_iff prior _ s P.h P.γ P.τ P.p P.κ k z).1 hz
  exact ⟨H.1,fun j hj t ht => (H.2 j hj t ht).trans (by linarith)⟩

theorem measurableSet_retainedSet (P : Parameters) (s : ℝ) (k : ℕ) :
    MeasurableSet (retainedSet prior P s k) := by
  have hM : 0≤potentialModulusConstant*P.p*P.D := by
    have hp:=P.exponent
    have hD:=P.dimension
    unfold potentialModulusConstant
    positivity
  apply measurableSet_picardRetainedStart prior _ s P.h P.γ P.τ P.p P.κ k
    (measurableSet_initialSet prior s P.D 128 P.L)
    ⟨0,interior_subset (timeDomain_geometry P.step_pos.le P.taper_pos P.origin_pos).2.2⟩
  intro j _hj z hz
  have H:=retainedSet_previous prior P s j hz
  have hLip : LipschitzOnWith ⟨potentialModulusConstant*P.p*P.D,hM⟩ (fun t => picardStartScore prior s P.p j t z) P.domain := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    rw [Real.dist_eq,dist_eq_norm]
    exact prefix_potential_modulus prior P s H.1 j H.2 ht hu
  exact hLip.continuousOn

def transportConstant : ℝ := 3*exp 5000000

theorem transportConstant_pos : 0<transportConstant := by unfold transportConstant; positivity

variable [DecidableEq ι]

set_option maxHeartbeats 1600000 in
theorem lintegral_exp_potential (P : Parameters) (s : ℝ) (hprior : MemLp id 2 prior)
    (hAmp : P.cA≤1/128) (hL : P.p*P.h*P.L≤transportReserve)
    (hD : P.p*P.h*sqrt P.D≤transportReserve) (hτ : P.τ≤1/(P.p*P.D))
    (k : ℕ) {t : ℂ} (ht : t∈P.domain) :
    (∫⁻ z in retainedSet prior P s k, ENNReal.ofReal (exp (picardStartScore prior s P.p k t z))
      ∂SqrtDiffusion.Channel.outputLaw prior s)≤ENNReal.ofReal transportConstant := by
  have hp : 0<P.p := by linarith [P.exponent]
  have hDim : 0<P.D := by linarith [P.dimension]
  have hLevel : 0≤P.L := by linarith [P.level]
  have hmargins:=transport_scalar_margins P hAmp hL hD
  have hStep : P.h*P.L≤1/12000000 := by
    have H:=mul_nonneg (show 0≤P.p-4 by linarith [P.exponent]) (mul_nonneg P.step_pos.le hLevel)
    unfold transportReserve at hL
    nlinarith
  have h0 : (0:ℂ)∈P.domain := interior_subset (timeDomain_geometry P.step_pos.le P.taper_pos P.origin_pos).2.2
  have hr : ‖t‖≤P.Hmax := norm_le_of_mem_centeredPicardTimeDomain P.taper_pos.le ht
  obtain hSmall | hSign:=small_or_positive_fluxCoeff_of_taper P.h P.γ P.τ t P.taper_pos.le P.taper_small
    (hr.trans P.short) ht
  · have hτ' := (le_div_iff₀ (mul_pos hp hDim)).1 hτ
    have hb : (potentialModulusConstant*P.p*P.D)*‖t‖≤5000000 := by
      have H:=mul_le_mul_of_nonneg_left hSmall (show 0≤potentialModulusConstant*P.p*P.D by unfold potentialModulusConstant; positivity)
      have G:=mul_le_mul_of_nonneg_left P.taper_small (show 0≤P.p*P.D*P.τ by have htau:=P.origin_pos; positivity)
      unfold potentialModulusConstant at *
      nlinarith
    have H:=lintegral_picardStartScore_le_of_small_time prior (SqrtDiffusion.Channel.outputLaw prior s)
      (initialSet prior s P.D 128 P.L) s P.h P.γ P.τ P.p P.κ
      (potentialModulusConstant*P.p*P.D) 5000000 k t (by simp) hb
      (fun z hz => by
        have H:=retainedSet_previous prior P s k hz
        simpa only [sub_zero] using prefix_potential_modulus prior P s H.1 k H.2 ht h0)
    exact H.trans (ENNReal.ofReal_le_ofReal (by unfold transportConstant; nlinarith [exp_pos (5000000:ℝ)]))
  · have H:=lintegral_picardStartScore_le_of_uniform_margins prior s P.p t k
      (retainedSet prior P s k) (measurableSet_retainedSet prior P s k) hprior hp
      (A:=P.A/4) (L:=iterationConstant*P.L) (D:=iterationConstant*P.L) (F:=128*P.L)
      (k:=sqrt P.L) (ε:=1/2) (T:=512*P.D) (c:=1/32) (K:=512*P.D) (H:=P.Hmax)
      (div_nonneg P.A_nonneg (by norm_num)) (by unfold iterationConstant; positivity)
      (by unfold iterationConstant; positivity) (by positivity) (sqrt_nonneg _) (by norm_num) (by norm_num)
      (by positivity) (by norm_num) (by positivity) P.Hmax_bounds.1 hr (hr.trans P.short)
      (fun σ hσ => hSign σ (by
        simp only [mem_insert_iff,mem_singleton_iff] at hσ
        rcases hσ with rfl|rfl <;> norm_num))
      (fun z hz => by
        have H:=retainedSet_previous prior P s k hz
        simpa only [mul_div_assoc,mul_comm] using prefix_size prior P s H.1 k H.2 k le_rfl t ht)
      (fun z₀ h₀ z₁ h₁ hMean => by
        have H₀:=retainedSet_previous prior P s k h₀
        have H₁:=retainedSet_previous prior P s k h₁
        convert prefix_pair prior P s hStep H₀.1 H₁.1 hMean k H₀.2 H₁.2 ht using 1; ring)
      (fun z hz => by
        have H:=retainedSet_previous prior P s k hz
        have H':=prefix_spatial_derivative prior P s hprior hStep H.1 k H.2 ht
        refine ⟨H'.1,?_⟩
        convert H'.2 using 1; ring)
      (fun z hz => (retainedSet_previous prior P s k hz).1.1)
      (fun z hz => (initialSet_caps prior s P.dimension (retainedSet_previous prior P s k hz).1).trace)
      (fun z hz => (initialSet_caps prior s P.dimension (retainedSet_previous prior P s k hz).1).radius prior s z (by norm_num))
      hmargins.1 hmargins.2.1 hmargins.2.2.1 hmargins.2.2.2.1
    have hExp : exp (P.transportB/2)≤exp 5000000 := exp_le_exp.mpr (by linarith [hmargins.2.2.2.2])
    apply H.trans
    change 2*ENNReal.ofReal (exp (P.transportB/2))≤ENNReal.ofReal transportConstant
    calc
      _≤2*ENNReal.ofReal (exp 5000000) := by gcongr
      _=ENNReal.ofReal (2*exp 5000000) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _≤_ := ENNReal.ofReal_le_ofReal (by unfold transportConstant; nlinarith [exp_pos (5000000:ℝ)])

/-- Ordinary nonnegative integral and genuine integrability for every index,
including k=0 on the untested initial set. -/
theorem integral_exp_potential (P : Parameters) (s : ℝ) (hprior : MemLp id 2 prior)
    (hAmp : P.cA≤1/128) (hL : P.p*P.h*P.L≤transportReserve)
    (hD : P.p*P.h*sqrt P.D≤transportReserve) (hτ : P.τ≤1/(P.p*P.D))
    (k : ℕ) {t : ℂ} (ht : t∈P.domain) :
    Integrable (fun z => exp (picardStartScore prior s P.p k t z))
      ((SqrtDiffusion.Channel.outputLaw prior s).restrict (retainedSet prior P s k)) ∧
    (∫ z in retainedSet prior P s k, exp (picardStartScore prior s P.p k t z)
      ∂SqrtDiffusion.Channel.outputLaw prior s)≤transportConstant := by
  have hBound:=lintegral_exp_potential prior P s hprior hAmp hL hD hτ k ht
  have hNonneg : 0≤ᵐ[(SqrtDiffusion.Channel.outputLaw prior s).restrict (retainedSet prior P s k)]
      (fun z => exp (picardStartScore prior s P.p k t z)) := ae_of_all _ (fun _ => exp_nonneg _)
  have hInt : Integrable (fun z => exp (picardStartScore prior s P.p k t z))
      ((SqrtDiffusion.Channel.outputLaw prior s).restrict (retainedSet prior P s k)) :=
    ⟨(continuous_exp.measurable.comp (measurable_picardStartScore prior s P.p k t)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNonneg).2 (hBound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff transportConstant_pos.le).1
  rw [ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  exact hBound

end SqrtDiffusion.CurrentMatching.Picard
