import SqrtDiffusion.Algorithm.NovemberFORSSourceReverseTransport
import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathExponential

/-! F.3 on the actual affine proposal and generated Gaussian/uniform mark.
The qualitative domination constant for this hot point is used for finiteness
only and disappears entirely from the quantitative estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def sourceFieldMark (g : V) (τ a : ℝ) (F : V → V) (x : V) (w : FactorTape d) : ℝ :=
  let p := candidateTapePathPair g τ (x,w)
  a*⟪p.2,F p.1⟫

theorem sourceFieldMark_measurable (g : V) (τ a : ℝ) (F : V → V) (hF : Measurable F) :
    Measurable (Function.uncurry (sourceFieldMark g τ a F)) := by
  have hP : Measurable (candidateTapePathPair g τ) := by
    change Measurable (fun w : V × FactorTape d => candidateTapePathPair g τ w)
    dsimp only [candidateTapePathPair,factorPathPair,CappedFORS.a,b,adot,bdot]; fun_prop
  exact measurable_const.mul (hP.snd.inner (hF.comp hP.fst))

def sourceFieldEnvelope (g : V) (τ a ell : ℝ) (F : V → V) : ℝ :=
  Real.exp (2-2*ell) * ∫ p : V × FactorTape d,
    Real.exp (2*ell*|sourceFieldMark g τ a F p.1 p.2|) ∂(CCDR.forsGaussian g τ).prod (factorLaw d)

def sourceFieldCoef (τ a ell : ℝ) : ℝ :=
  4*ell^2*a^2*(8*Real.pi^2/27)*τ

set_option maxHeartbeats 1600000 in
theorem sourceField_trueRow_selfBound_seed (trueRow : Measure V) (g : V) {τ a ell : ℝ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hℓ : 2 ≤ ell)
    (F : V → V) (hF : Measurable F)
    (hP : trueRow = (CCDR.forsGaussian g τ).tilted (CCDR.markMean (factorLaw d) (sourceFieldMark g τ a F)))
    (hseed : (∃ c : ℝ≥0∞, c ≠ ∞ ∧ CCDR.forsGaussian g τ ≤ c • trueRow) ∨
      Integrable (fun x=>Real.exp (sourceFieldCoef τ a ell*‖F x‖^2)) (CCDR.forsGaussian g τ))
    (hfin : Integrable (fun x=>Real.exp (sourceFieldCoef τ a ell*‖F x‖^2)) trueRow) :
    let ref := (CCDR.forsGaussian g τ).tilted (CCDR.clippedMean (factorLaw d) 1 (sourceFieldMark g τ a F))
    let e := sourceFieldEnvelope g τ a ell F
    klDiv trueRow ref ≠ ∞ ∧ (klDiv trueRow ref).toReal ≤ e ∧
      e^2 ≤ (1+e)*(4*Real.exp (8-4*ell) *
        (∫ x,Real.exp (sourceFieldCoef τ a ell*‖F x‖^2) ∂trueRow)) := by
  intro ref e
  let W := sourceFieldMark g τ a F
  let G := CCDR.forsGaussian g τ
  let σ := ((2*ell)*a)^2/2*(8*Real.pi^2/27*τ)
  let f := fun x=>Real.exp (σ*‖F x‖^2)
  let U := fun p : V × FactorTape d => Real.exp ((2*ell)*|W p.1 p.2|)
  have hUM : Measurable U := (measurable_const.mul
    (continuous_abs.measurable.comp (sourceFieldMark_measurable g τ a F hF))).exp
  have hfM : Measurable f := (measurable_const.mul (hF.norm.pow_const 2)).exp
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hcoef : 2*σ=sourceFieldCoef τ a ell := by dsimp [σ,sourceFieldCoef]; ring
  have hf2 (x : V) : (f x)^2=Real.exp (sourceFieldCoef τ a ell*‖F x‖^2) := by
    dsimp [f]; rw [pow_two,←Real.exp_add,←hcoef]; congr 1; ring
  have hi2 : Integrable (fun x=>(f x)^2) trueRow := by simpa only [hf2] using hfin
  have hi2G : Integrable (fun x=>(f x)^2) G := by
    rcases hseed with ⟨c,hc,hq⟩ | hgauss
    · exact (hi2.smul_measure hc).mono_measure hq
    · simpa only [hf2] using hgauss
  have hf1 (x : V) : 1≤f x := Real.one_le_exp (mul_nonneg hσ0 (sq_nonneg _))
  have hf0 (x : V) : 0≤f x := Real.exp_nonneg _
  have hfi : Integrable f G := hi2G.mono' hfM.aestronglyMeasurable (.of_forall (fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 x)]; nlinarith only [hf1 x,mul_nonneg (hf0 x) (sub_nonneg.mpr (hf1 x))]))
  have hUL := candidateTapePathPair_exp_abs_score_le g hτ ((2*ell)*a) F hF
  have hID (p : V × FactorTape d) : (2*ell)*|W p.1 p.2| =
      ((2*ell)*a)*|⟪(candidateTapePathPair g τ p).2,F (candidateTapePathPair g τ p).1⟫| := by
    dsimp only [W,sourceFieldMark]; rw [abs_mul,abs_of_nonneg ha]; ring
  have hraw : (∫⁻ p, ENNReal.ofReal (U p) ∂G.prod (factorLaw d)) ≤
      2*(∫⁻ x,ENNReal.ofReal (f x) ∂G) := by simpa only [U,hID,f,σ,G] using hUL
  have hfInt := ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf0)
  rw [←hfInt] at hraw
  have hU0 (p : V × FactorTape d) : 0≤U p := Real.exp_nonneg _
  have hUI : Integrable U (G.prod (factorLaw d)) :=
    ⟨hUM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hU0)).mpr
      (hraw.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))⟩
  have hU := ofReal_integral_eq_lintegral_ofReal hUI (.of_forall hU0)
  rw [←hU] at hraw
  have hreal : (∫ p,U p ∂G.prod (factorLaw d)) ≤ 2*(∫ x,f x ∂G) := by
    have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hraw
    simpa only [ENNReal.toReal_ofReal (integral_nonneg hU0),ENNReal.toReal_mul,ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (integral_nonneg hf0)] using hn
  have hres := CCDR.source_true_row_selfBound G (factorLaw d) W (sourceFieldMark_measurable g τ a F hF)
    (B:=1) (ell:=2*ell) (by norm_num) (by linarith only [hℓ]) hUI f hfM hf0 (hP ▸ hi2)
    (C:=2) (by norm_num) hreal
  dsimp only at hres
  rw [←hP] at hres
  simpa only [W,G,one_mul,mul_one,show 2*(2*ell)=4*ell by ring,
    show (2:ℝ)^2=4 by norm_num,hf2,e,sourceFieldEnvelope,ref] using hres

theorem sourceField_trueRow_selfBound (trueRow : Measure V) (g : V) {τ a ell : ℝ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hℓ : 2 ≤ ell)
    (F : V → V) (hF : Measurable F)
    (hP : trueRow = (CCDR.forsGaussian g τ).tilted (CCDR.markMean (factorLaw d) (sourceFieldMark g τ a F)))
    (hdom : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ CCDR.forsGaussian g τ ≤ c • trueRow)
    (hfin : Integrable (fun x=>Real.exp (sourceFieldCoef τ a ell*‖F x‖^2)) trueRow) :
    let ref := (CCDR.forsGaussian g τ).tilted (CCDR.clippedMean (factorLaw d) 1 (sourceFieldMark g τ a F))
    let e := sourceFieldEnvelope g τ a ell F
    klDiv trueRow ref ≠ ∞ ∧ (klDiv trueRow ref).toReal ≤ e ∧
      e^2 ≤ (1+e)*(4*Real.exp (8-4*ell) *
        (∫ x,Real.exp (sourceFieldCoef τ a ell*‖F x‖^2) ∂trueRow)) := by
  exact sourceField_trueRow_selfBound_seed trueRow g hτ ha hℓ F hF hP (.inl hdom) hfin

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
