import DiffusionLower.Revision20261203.PreprocessingWrappedRecognition
import DiffusionLower.Revision20261203.PreprocessingWrappedTargetScale

/-! The genuinely variance-two target remains close to a periodic private codeword. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

def currentPeriodicCenters {m n : ℕ} (U : Fin n → Euc m) (ell : ℝ) : Set (Euc m) :=
  Set.range (fun q : Fin n × (Fin m → ℤ) => U q.1+latticeShift ell q.2)

theorem periodicPayload_centers_mass {m n : ℕ} (U : Fin n → Euc m) (ell v : ℝ)
    (h0 : empiricalWrappedKernel U ell v 0≠0) (h1 : empiricalWrappedKernel U ell v 0≠∞) :
    periodicPayload U ell v (currentPeriodicCenters U ell)=1 := by
  have hV : MeasurableSet (currentPeriodicCenters U ell) := Set.countable_range _ |>.measurableSet
  unfold periodicPayload
  rw [Measure.smul_apply,smul_eq_mul]
  have hA : rawPeriodicPayload U ell v (currentPeriodicCenters U ell)=rawPeriodicPayload U ell v Set.univ := by
    unfold rawPeriodicPayload
    rw [Measure.sum_apply _ hV,Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro q
    simp [Measure.smul_apply,Measure.dirac_apply' _ hV,show U q.1+latticeShift ell q.2∈currentPeriodicCenters U ell from ⟨q,rfl⟩]
  rw [hA,rawPeriodicPayload_mass,ENNReal.inv_mul_cancel h0 h1]

theorem periodicPayload_true_recognition_variance {m n : ℕ} (U : Fin n → Euc m) (ell v t R : ℝ)
    (h0 : empiricalWrappedKernel U ell v 0≠0) (h1 : empiricalWrappedKernel U ell v 0≠∞) :
    stdGaussian (Euc m) {g | ‖sqrt t • g‖≤R}≤
      smoothed (periodicPayload U ell v) t (periodicPayloadRecognition U ell R) := by
  let P := periodicPayload U ell v
  let G := stdGaussian (Euc m)
  let V := currentPeriodicCenters U ell
  let S := periodicPayloadRecognition U ell R
  let _ : IsProbabilityMeasure P := periodicPayload_probability U ell v h0 h1
  have hV : MeasurableSet V := Set.countable_range _ |>.measurableSet
  have hS := measurable_periodicPayloadRecognition U ell R
  have hV1 := periodicPayload_centers_mass U ell v h0 h1
  have hMap : Measurable (fun p : Euc m × Euc m => p.1+sqrt t • p.2) := by fun_prop
  unfold smoothed
  rw [Measure.map_apply hMap hS,Measure.prod_apply (hS.preimage hMap)]
  have hPoint (z : Euc m) (hz : z∈V) :
      G {g | ‖sqrt t • g‖≤R}≤G (Prod.mk z ⁻¹' ((fun p : Euc m × Euc m => p.1+sqrt t • p.2) ⁻¹' S)) := by
    apply measure_mono
    intro g hg
    obtain ⟨q,hq⟩ := hz
    change z+sqrt t • g∈S
    rw [← hq]
    apply mem_iUnion.mpr
    refine ⟨q,?_⟩
    change dist ((U q.1+latticeShift ell q.2)+sqrt t • g) (U q.1+latticeShift ell q.2)≤R
    simpa only [dist_eq_norm,add_sub_cancel_left,Set.mem_ofPred_eq] using hg
  calc
    _ = ∫⁻z in V,G {g | ‖sqrt t • g‖≤R} ∂P := by rw [setLIntegral_const,hV1,mul_one]
    _ ≤ ∫⁻z in V,G (Prod.mk z ⁻¹' ((fun p : Euc m × Euc m => p.1+sqrt t • p.2) ⁻¹' S)) ∂P :=
      lintegral_mono_ae ((ae_restrict_iff' hV).mpr (Filter.Eventually.of_forall hPoint))
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem current_wrapped_noise_two_mass (m : ℕ) :
    ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2))≤
      stdGaussian (Euc m) {g | ‖sqrt (2:ℝ) • g‖≤2*sqrt (m:ℝ)} := by
  let G := stdGaussian (Euc m)
  let E := {g : Euc m | ‖sqrt (2:ℝ) • g‖≤2*sqrt (m:ℝ)}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hSub : Eᶜ⊆{g : Euc m | (2*m:ℝ)≤‖g‖^2} := by
    intro g hg
    have hh : 2*sqrt (m:ℝ)<‖sqrt (2:ℝ) • g‖ := not_le.mp hg
    have hs := (sq_le_sq₀ (by positivity : 0≤2*sqrt (m:ℝ)) (norm_nonneg _)).mpr hh.le
    rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg m),sq_sqrt (by norm_num : (0:ℝ)≤2)] at hs
    change (2*m:ℝ)≤‖g‖^2
    nlinarith
  have hTail : G Eᶜ≤ENNReal.ofReal ((2/exp 1)^((m:ℝ)/2)) := by
    have hh := ENNReal.ofReal_le_ofReal (Cloud.gaussian_normSq_tail m)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    exact (measure_mono hSub).trans hh
  change _≤G E
  rw [←compl_compl E,measure_compl hE.compl (measure_ne_top _ _),measure_univ]
  rw [←ENNReal.ofReal_one,ENNReal.ofReal_sub (p:=1) (q:=(2/exp 1)^((m:ℝ)/2)) (by positivity)]
  exact tsub_le_tsub_left hTail _

end DiffusionLower.CurrentManuscript
