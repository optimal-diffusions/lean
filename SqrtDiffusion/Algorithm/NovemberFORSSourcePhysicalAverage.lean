import SqrtDiffusion.Algorithm.NovemberFORSSourcePhysicalClip
import SqrtDiffusion.Algorithm.NovemberFORSPhysicalIncrementMGF
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Cumulative F.3 estimate under the *true hot marginal*. Finiteness of
conditional increment moments follows from Fubini on the true joint; the
qualitative per-hot-row Gaussian lower bound may be arbitrarily small. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 900000 in
theorem sourceFieldEnvelope_measurable {Y : Type*} [MeasurableSpace Y]
    (g : Y → V) (hg : Measurable g) (τ α ell : ℝ) (F : Y → V → V)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun y=>sourceFieldEnvelope (g y) τ α ell (F y)) := by
  let m := (stdGaussian V).prod (factorLaw d)
  let φ := fun y (p : V × FactorTape d) => (g y+Real.sqrt τ • p.1,p.2)
  have hφ (y : Y) : MeasurePreserving (φ y) m ((CCDR.forsGaussian (g y) τ).prod (factorLaw d)) :=
    (show MeasurePreserving (fun a : V=>g y+Real.sqrt τ • a) (stdGaussian V)
      (CCDR.forsGaussian (g y) τ) from ⟨by fun_prop,rfl⟩).prod (MeasurePreserving.id _)
  let H := fun y (p : V × FactorTape d) =>
    Real.exp (2*ell*|sourceFieldMark (g y) τ α (F y) (φ y p).1 (φ y p).2|)
  have hpos : Measurable (fun p : Y × (V × FactorTape d)=>candidateTapePathPair (g p.1) τ (φ p.1 p.2)) := by
    dsimp only [φ,candidateTapePathPair,factorPathPair,a,b,adot,bdot]
    fun_prop
  have hFm := hF.comp (measurable_fst.prodMk hpos.fst)
  have hmark : Measurable (fun p : Y × (V × FactorTape d) =>
      α*⟪(candidateTapePathPair (g p.1) τ (φ p.1 p.2)).2, F p.1 (candidateTapePathPair (g p.1) τ (φ p.1 p.2)).1⟫) :=
    measurable_const.mul (hpos.snd.inner hFm)
  have hHH : Measurable (Function.uncurry H) := (measurable_const.mul (continuous_abs.measurable.comp hmark)).exp
  have he (y : Y) : sourceFieldEnvelope (g y) τ α ell (F y) = Real.exp (2-2*ell)*(∫ p,H y p ∂m) := by
    unfold sourceFieldEnvelope
    congr 1
    have hh := sourceFieldMark_measurable (g y) τ α (F y) (hF.of_uncurry_left)
    have hE : Measurable (fun p : V × FactorTape d =>
      Real.exp (2*ell*|sourceFieldMark (g y) τ α (F y) p.1 p.2|)) :=
      (measurable_const.mul (continuous_abs.measurable.comp hh)).exp
    rw [←(hφ y).map_eq,integral_map (hφ y).measurable.aemeasurable hE.aestronglyMeasurable]
  simp_rw [he]
  exact measurable_const.mul hHH.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1600000 in
/-- End of the localization bootstrap: produce a forward KL bound directly
from the true *joint* increment MGF. The two geometric hypotheses are
the exact posterior log-potential identity and the proposal lower sandwich. -/
theorem sourceField_marginal_accuracy_seed (hot : Measure V) [IsProbabilityMeasure hot]
    (K : Kernel V V) [IsMarkovKernel K] (g : V → V) (hg : Measurable g) {τ a ell s : ℝ}
    (hτ : 0≤τ) (ha : 0≤a) (hℓ : 2≤ell) (hs : 0≤s)
    (F : V → V → V) (hF : Measurable (Function.uncurry F))
    (hP : ∀ᵐ y ∂hot, K y = (CCDR.forsGaussian (g y) τ).tilted
      (CCDR.markMean (factorLaw d) (sourceFieldMark (g y) τ a (F y))))
    (hdom : ∀ᵐ y ∂hot, (∃ c : ℝ≥0∞, c≠∞ ∧ CCDR.forsGaussian (g y) τ ≤ c • K y) ∨
      Integrable (fun x=>Real.exp (sourceFieldCoef τ a ell*‖F y x‖^2)) (CCDR.forsGaussian (g y) τ))
    {M : ℝ} (hM0 : 0≤M)
    (hmom : (∫⁻ p : V × V, ENNReal.ofReal (Real.exp (sourceFieldCoef τ a ell*‖F p.1 p.2‖^2))
      ∂hot ⊗ₘ K) ≤ ENNReal.ofReal M)
    (hbudget : 4*Real.exp (8-4*ell)*M ≤ Real.exp (-2*s)/4) :
    (∫⁻ y,klDiv (K y) ((CCDR.forsGaussian (g y) τ).tilted
      (CCDR.clippedMean (factorLaw d) 1 (sourceFieldMark (g y) τ a (F y)))) ∂hot) ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  let e := fun y=>sourceFieldEnvelope (g y) τ a ell (F y)
  let H := fun p : V × V=>Real.exp (sourceFieldCoef τ a ell*‖F p.1 p.2‖^2)
  let D := 4*Real.exp (8-4*ell)
  let m := fun y=>D*(∫ x,H (y,x) ∂K y)
  have heM : Measurable e := sourceFieldEnvelope_measurable g hg τ a ell F hF
  have hHM : Measurable H := (measurable_const.mul (hF.norm.pow_const 2)).exp
  have hmM : Measurable m := measurable_const.mul (hHM.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have hH0 (p : V × V) : 0≤H p := Real.exp_nonneg _
  have hD : 0≤D := by dsimp [D]; positivity
  have hm0 (y : V) : 0≤m y := mul_nonneg hD (integral_nonneg fun x=>hH0 (y,x))
  have he0 (y : V) : 0≤e y := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _=>Real.exp_nonneg _)
  have hI : Integrable H (hot ⊗ₘ K) :=
    ⟨hHM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hH0)).mpr (hmom.trans_lt ENNReal.ofReal_lt_top)⟩
  have hf := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI
  have hmInt : Integrable (fun y=>∫ x,H (y,x) ∂K y) hot := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hH0 _)] using hf.2
  have hmI : Integrable m hot := hmInt.const_mul D
  have hpb : ∀ᵐ y ∂hot,
      (klDiv (K y) ((CCDR.forsGaussian (g y) τ).tilted
      (CCDR.clippedMean (factorLaw d) 1 (sourceFieldMark (g y) τ a (F y)))) ≤ ENNReal.ofReal (e y)) ∧
        (e y)^2 ≤ (1+e y)*m y := by
    filter_upwards [hP,hdom,hf.1] with y hy hd hi
    obtain ⟨hn,hkl,hb⟩ := sourceField_trueRow_selfBound_seed (K y) (g y) hτ ha hℓ (F y) hF.of_uncurry_left hy hd hi
    exact ⟨(ENNReal.ofReal_toReal hn).symm.le.trans (ENNReal.ofReal_le_ofReal hkl),hb⟩
  have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmom
  rw [←ofReal_integral_eq_lintegral_ofReal hI (.of_forall hH0),
    ENNReal.toReal_ofReal (integral_nonneg hH0),ENNReal.toReal_ofReal hM0] at htot
  have hmB : (∫ y,m y ∂hot)≤Real.exp (-2*s)/4 := by
    change (∫ y,D*(∫ x,H (y,x) ∂K y) ∂hot) ≤ _
    rw [integral_const_mul,←Measure.integral_compProd hI]
    exact (mul_le_mul_of_nonneg_left htot hD).trans hbudget
  have ⟨heI,he⟩ := CCDR.clip_bootstrap_accuracy hot e m heM hmM (.of_forall he0) (.of_forall hm0)
    hmI (hpb.mono fun _ hy=>hy.2) hs hmB
  apply (lintegral_mono_ae (hpb.mono fun _ hy=>hy.1)).trans
  rw [←ofReal_integral_eq_lintegral_ofReal heI (.of_forall he0)]
  exact ENNReal.ofReal_le_ofReal he

theorem sourceField_marginal_accuracy (hot : Measure V) [IsProbabilityMeasure hot]
    (K : Kernel V V) [IsMarkovKernel K] (g : V → V) (hg : Measurable g) {τ a ell s : ℝ}
    (hτ : 0≤τ) (ha : 0≤a) (hℓ : 2≤ell) (hs : 0≤s)
    (F : V → V → V) (hF : Measurable (Function.uncurry F))
    (hP : ∀ᵐ y ∂hot, K y = (CCDR.forsGaussian (g y) τ).tilted
      (CCDR.markMean (factorLaw d) (sourceFieldMark (g y) τ a (F y))))
    (hdom : ∀ᵐ y ∂hot, ∃ c : ℝ≥0∞, c≠∞ ∧ CCDR.forsGaussian (g y) τ ≤ c • K y)
    {M : ℝ} (hM0 : 0≤M)
    (hmom : (∫⁻ p : V × V, ENNReal.ofReal (Real.exp (sourceFieldCoef τ a ell*‖F p.1 p.2‖^2))
      ∂hot ⊗ₘ K) ≤ ENNReal.ofReal M)
    (hbudget : 4*Real.exp (8-4*ell)*M ≤ Real.exp (-2*s)/4) :
    (∫⁻ y,klDiv (K y) ((CCDR.forsGaussian (g y) τ).tilted
      (CCDR.clippedMean (factorLaw d) 1 (sourceFieldMark (g y) τ a (F y)))) ∂hot) ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  exact sourceField_marginal_accuracy_seed hot K g hg hτ ha hℓ hs F hF hP
    (hdom.mono fun _ hx=>Or.inl hx) hM0 hmom hbudget

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
