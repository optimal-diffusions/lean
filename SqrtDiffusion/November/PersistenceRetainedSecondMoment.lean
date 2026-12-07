import SqrtDiffusion.November.PersistencePosteriorTensor
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Mat" => EuclideanSpace ℝ (ι×ι)

/-- Frobenius bound from an absolute-density split at one unit of real log weight. -/
theorem persistence_split_tensor {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (U : Ω→E) (B : Ω→ℂ) (mB : Measurable B) (Z : ℂ) (den : 3/4≤‖Z‖) {L : ℝ} :
    let T := fun x => persistenceOuter (U x)
    let hi := {x | 1≤(B x).re}.indicator (fun x => exp (B x).re)
    let F := fun x => ‖Complex.exp (B x)/Z‖ • T x
    Integrable T ν → ‖∫ x,T x ∂ν‖≤L →
    Integrable (fun x => hi x*‖U x‖^2) ν → (∫ x,hi x*‖U x‖^2 ∂ν)≤1 →
    Integrable F ν ∧ ‖∫ x,F x ∂ν‖≤(4/3)*(exp 1*L+1) := by
  classical
  intro T hi F iT low' ih sh
  let big := {x | 1≤(B x).re}
  let lo := bigᶜ.indicator (fun x => exp (B x).re)
  have mBig : MeasurableSet big := measurableSet_le measurable_const (Complex.measurable_re.comp mB)
  have mhi : Measurable hi := (continuous_exp.measurable.comp (Complex.measurable_re.comp mB)).indicator mBig
  have mlo : Measurable lo := (continuous_exp.measurable.comp (Complex.measurable_re.comp mB)).indicator mBig.compl
  have pos x : 0≤hi x := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have lob x : lo x∈Icc 0 (exp 1) := by
    by_cases hx : x∈big
    · rw [show lo x=0 from indicator_of_notMem (notMem_compl_iff.mpr hx) _];exact ⟨le_rfl,(exp_pos _).le⟩
    · rw [show lo x=exp (B x).re from indicator_of_mem hx _];exact ⟨(exp_pos _).le,exp_le_exp.mpr (le_of_not_ge hx)⟩
  have xy x y : 0≤⟪T x,T y⟫_ℝ := by rw [show ⟪T x,T y⟫_ℝ=⟪U x,U y⟫_ℝ^2 from persistence_outer_inner _ _];positivity
  obtain ⟨il,sl⟩ := persistence_positive_kernel_dominated ν T iT xy lo mlo (exp_pos _).le lob
  have iht : Integrable (fun x => hi x • T x) ν := ih.mono' (mhi.aestronglyMeasurable.smul iT.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_smul,Real.norm_of_nonneg (pos x),show ‖T x‖=‖U x‖^2 from persistence_outer_norm _])
  have bh : ‖∫ x,hi x • T x ∂ν‖≤1 := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_smul,Real.norm_of_nonneg (pos _),T,persistence_outer_norm] using sh
  have eq : F=fun x => (1/‖Z‖) • (lo x • T x+hi x • T x) := by
    funext x
    have sum : lo x+hi x=exp (B x).re := by
      change bigᶜ.indicator _ x+big.indicator _ x=_
      by_cases h : x∈big <;> simp [h]
    change ‖Complex.exp (B x)/Z‖ • T x=_
    rw [norm_div,Complex.norm_exp,←add_smul,sum,smul_smul];congr 1;ring
  rw [eq]
  refine ⟨(il.add iht).smul (1/‖Z‖:ℝ),?_⟩
  rw [integral_smul,integral_add il iht,norm_smul,Real.norm_of_nonneg (by positivity)]
  have tbd := (norm_add_le _ _).trans (add_le_add sl bh)
  have cap := tbd.trans (add_le_add (mul_le_mul_of_nonneg_left low' (exp_pos _).le) le_rfl)
  have inv : 1/‖Z‖≤4/3 := (div_le_iff₀ (show 0<‖Z‖ by linarith only [den])).mpr (by linarith only [den])
  exact mul_le_mul inv cap (norm_nonneg _) (by norm_num)

/-- Physical Frobenius estimate for the absolute normalized complex
posterior raw second moment in the flow-regularity appendix. -/
theorem persistence_retained_second_moment (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K V p ℓ L : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hK : 1≤K) (hp : 2≤p)
    (t : ℂ) (d : E×E) (ht : ‖t‖≤1/2) (size : ‖d.1‖+‖d.2‖≤V*‖t‖) (prec : 8*p*‖t‖≤1/32)
    (retained : startPicardPotential π₀ s p z t d≤ℓ) (amp : ℓ/p∈Icc 0 (1/256:ℝ))
    (tail : (128*K)^2*exp (ℓ+2-p)≤1) (low : sqrt (covarianceEnergy π₀ s z)≤L) :
    let ν := posterior π₀ s z
    let f := fun x => Complex.exp (startPicardExponent π₀ s z t d x)
    let Z := ∫ x,f x ∂ν
    let U := posteriorFluctuation π₀ s z
    let F := fun x => ‖f x/Z‖ • persistenceOuter (U x)
    Integrable F ν ∧ ‖∫ x,F x ∂ν‖≤(4/3)*(exp 1*L+1) := by
  intro ν f Z U F
  let B := startPicardExponent π₀ s z t d
  have mU : Measurable (posteriorFluctuation π₀ s z) := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have mB : Measurable B := by
    change Measurable (fun x : E => startPicardExponent π₀ s z t d x)
    dsimp only [startPicardExponent];fun_prop (disch := assumption)
  have den := persistence_retained_denominator π₀ good hp t d ht size prec retained
    ((persistence_amplification_l2 amp).1.trans (persistence_amplification_l2 amp).2)
  have raw := persistence_posterior_outer_norm π₀ hπ s z
  have ht' := persistence_retained_tail_trace π₀ good hK hp t d ht size prec retained tail
  exact persistence_split_tensor ν U B mB Z den raw.1 (raw.2.le.trans low) ht'.1 ht'.2
end SqrtDiffusion.November
