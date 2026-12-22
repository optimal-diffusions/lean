import SqrtDiffusion.Diffusion.RelativeBorelWeakDrift
import SqrtDiffusion.Algorithm.IntervalACGuide

/-! Genuine interval-AC guides are removed from arbitrary filtered weak
solutions by deterministic path subtraction. The original Brownian driver and
filtration are retained; no derivative bound or law identity is assumed. -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- The actual continuous extension of the original interval-AC guide. -/
def intervalACGuidePath (hh : 0≤h) (gamma : ℝ → EuclideanSpace ℝ ι)
    (hAC : AbsolutelyContinuousOnInterval gamma 0 h) : VectorPath 0 h ι :=
  ⟨fun t => intervalACExtension h gamma t,
    (continuous_intervalACExtension h hh gamma hAC).comp continuous_subtype_val⟩

/-- Literal original source drift, using the genuine guide derivative. -/
def intervalACReferenceDrift (h alpha : ℝ) (gamma : ℝ → EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  intervalACDerivative h gamma u-alpha • (z-gamma u)+f u z

/-- Drift after subtracting the guide; its derivative has canceled. -/
def intervalACCenteredDrift (h alpha : ℝ) (gamma : ℝ → EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -alpha • y+f u (y+intervalACExtension h gamma u)

/-- The constructed path agrees with every original closed-interval guide value. -/
theorem intervalACGuidePath_apply (hh : 0≤h) (gamma : ℝ → EuclideanSpace ℝ ι)
    (hAC : AbsolutelyContinuousOnInterval gamma 0 h) (t : Icc (0 : ℝ) h) :
    intervalACGuidePath hh gamma hAC t=gamma t :=
  intervalACExtension_eqOn h hh gamma hAC t.property

/-- Relative joint Borel measurability needs no regularity of the guide derivative. -/
theorem measurable_intervalACCenteredDrift (hh : 0≤h) (alpha : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2)) :
    Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι =>
      intervalACCenteredDrift h alpha gamma f p.1 p.2) := by
  have hg : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι =>
      intervalACExtension h gamma p.1) :=
    (continuous_intervalACExtension h hh gamma hAC).measurable.comp
      (measurable_subtype_coe.comp measurable_fst)
  exact (measurable_snd.const_smul (-alpha)).add
    (hfm.comp (measurable_fst.prodMk (measurable_snd.add hg)))

/-- The linear centered term and the original bounded perturbation give genuine
relative local bounds, independently of the guide derivative. -/
theorem locallyBounded_intervalACCenteredDrift (alpha beta : ℝ) (halpha : 0≤alpha)
    (hbeta : 0≤beta) (gamma : ℝ → EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta) :
    IsLocallyBoundedDrift h (intervalACCenteredDrift h alpha gamma f) := by
  intro p
  refine ⟨{q | ‖q.2‖<‖p.2‖+1},isOpen_lt continuous_snd.norm continuous_const,
    by simp only [mem_ofPred_eq]; linarith,alpha*(‖p.2‖+1)+beta,by positivity,?_⟩
  intro q hq
  have hn : ‖-alpha • q.2‖=alpha*‖q.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg halpha]
  exact (norm_add_le _ _).trans (by
    rw [hn]
    exact add_le_add (mul_le_mul_of_nonneg_left hq.le halpha) (hfb q.1 _))

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Subtracting the actual AC guide gives an actual weak solution with the SAME
original Brownian driver, measure and filtration. Only original total drift
integrability is used; no separate perturbation integrability is assumed. -/
theorem IsWeakAdditiveSolution.center_intervalACGuide
    (hh : 0≤h) (alpha eta : ℝ) (gamma : ℝ → EuclideanSpace ℝ ι)
    (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}
    (hsol : IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma f) F Q B X) :
    IsWeakAdditiveSolution hh eta 0 (intervalACCenteredDrift h alpha gamma f) F Q B
      (fun omega => X omega-intervalACGuidePath hh gamma hAC) := by
  let G := intervalACGuidePath hh gamma hAC
  have hD := integrable_intervalACDerivative h hh gamma hAC
  have he (omega : Ω) (u : ℝ) (hu : u∈Icc (0 : ℝ) h) :
      intervalACCenteredDrift h alpha gamma f u
        (forcingExtension hh (X omega-G) u) =
      intervalACReferenceDrift h alpha gamma f u
        (forcingExtension hh (X omega) u)-intervalACDerivative h gamma u := by
    rw [forcingExtension_of_mem hh _ hu,forcingExtension_of_mem hh _ hu]
    change -alpha • (X omega ⟨u,hu⟩-intervalACExtension h gamma u)+
      f u (X omega ⟨u,hu⟩-intervalACExtension h gamma u+intervalACExtension h gamma u) =
      intervalACDerivative h gamma u-alpha • (X omega ⟨u,hu⟩-gamma u)+
        f u (X omega ⟨u,hu⟩)-intervalACDerivative h gamma u
    rw [sub_add_cancel,intervalACExtension_eqOn h hh gamma hAC hu,neg_smul]
    abel
  refine ⟨hsol.brownian,hsol.measurable.sub measurable_const,?_,?_,?_⟩
  · intro t
    exact (hsol.adapted t).sub stronglyMeasurable_const
  · filter_upwards [hsol.drift_integrable] with omega hi
    apply (hi.sub hD.intervalIntegrable).congr
    intro u hu
    rw [uIoc_of_le hh] at hu
    exact (he omega u ⟨hu.1.le,hu.2⟩).symm
  · filter_upwards [hsol.equation,hsol.drift_integrable] with omega hX hi
    intro t
    have hi' := hi.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le hh]
      exact Icc_subset_Icc le_rfl t.property.2)
    have hI : (∫ u in (0 : ℝ)..t.val,intervalACCenteredDrift h alpha gamma f u
        (forcingExtension hh (X omega-G) u)) =
        (∫ u in (0 : ℝ)..t.val,intervalACReferenceDrift h alpha gamma f u
          (forcingExtension hh (X omega) u))-
        ∫ u in (0 : ℝ)..t.val,intervalACDerivative h gamma u := by
      rw [← intervalIntegral.integral_sub hi' hD.intervalIntegrable]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.property.1] at hu
      exact he omega u ⟨hu.1,hu.2.trans t.property.2⟩
    change X omega t-intervalACExtension h gamma t = 0+Real.sqrt (2*eta) • B omega t+_
    rw [hI,hX t]
    simp only [intervalACExtension,zero_add]
    abel

/-- Full original-source weak uniqueness for any genuine interval-AC guide.
Centering derives the locally bounded equation and actual addition-back
pushforwards; no target law or guide derivative bound is a premise. -/
theorem uniqueness_in_law_intervalACGuide
    (hh : 0≤h) (eta alpha beta : ℝ) (heta : 0<eta) (halpha : 0≤alpha) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {F' : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ξ)}
    {Q : Measure Ω} {R : Measure Ξ} {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}
    (hsolX : IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma f) F Q B X)
    (hsolY : IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma f) F' R C Y) : Q.map X=R.map Y := by
  have hcX := IsWeakAdditiveSolution.center_intervalACGuide hh alpha eta gamma hAC f hsolX
  have hcY := IsWeakAdditiveSolution.center_intervalACGuide hh alpha eta gamma hAC f hsolY
  have hlaw := hcX.uniqueness_in_law_relativeBorel heta
    (measurable_intervalACCenteredDrift hh alpha gamma hAC f hfm)
    (locallyBounded_intervalACCenteredDrift alpha beta halpha hbeta gamma f hfb) hcY
  let A : VectorPath 0 h ι → VectorPath 0 h ι := fun w => w+intervalACGuidePath hh gamma hAC
  have hA : Measurable A := measurable_id.add measurable_const
  have he := congrArg (Measure.map A) hlaw
  rw [Measure.map_map hA hcX.measurable,Measure.map_map hA hcY.measurable] at he
  simpa only [A,Function.comp_def,sub_add_cancel] using he

end SqrtDiffusion.Algorithm
