import DiffusionLower.CurrentManuscript.PreprocessingExponentialBounds
import DiffusionLower.Revision20261203.PreprocessingLabeledTargetCalibration
import DiffusionLower.Revision20261203.PreprocessingActualExposure

/-! Literal unseen-label target mass and exact exposed-label count for the current preprocessing construction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

theorem current_dense_labeled_unseen_mass [DecidableEq I] (c : I → Euc r)
    (books : I → Dense.Revised.Book m M) (seen : Finset I)
    (hm : 0<m) (hM : 1≤M) {a β ω : ℝ} (ha : 0<a) (hb : 0≤β) (hb' : β≤1)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hω : (Fintype.card I:ℝ)*exp (-a/32)+exp (-(m:ℝ)/20)≤ω) (hω' : ω≤1) :
    β*(1-ω)*(1-(seen.card:ℝ)/Fintype.card I)≤
      (smoothed (ambientLabeledDensePrior c books β) 1).real (denseUnseenTest c books (Finset.univ \ seen)) := by
  let ν := fun i => Dense.Revised.prior (books i) β
  let _ : IsProbabilityMeasure (ambientLabeledDensePrior c books β) := ambientLabeledPrior_probability c ν
    (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hb')
  let _ := isProbabilityMeasure_smoothed (ambientLabeledDensePrior c books β) 1
  let U : Finset I := Finset.univ \ seen
  let α := (Fintype.card I:ℝ)*exp (-a/32)
  let f := exp (-(m:ℝ)/20)
  have hα0 : 0≤α := by dsimp [α]; positivity
  have hf0 : 0≤f := (exp_pos _).le
  have hα1 : α≤1 := by change α+f≤ω at hω; linarith
  have hf1 : f≤1 := by change α+f≤ω at hω; linarith
  have hβF : 0≤(1-f)*β := mul_nonneg (sub_nonneg.mpr hf1) hb
  have hh := actual_dense_labeled_test_target_mass c books U hm hM ha hb hb' hSep
  have ht : (1-ENNReal.ofReal α).toReal=1-α := by
    rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hα1) (by simp),
      ENNReal.toReal_one,ENNReal.toReal_ofReal hα0]
  have hR := ENNReal.toReal_mono (measure_ne_top _ _) hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hR
  change (Fintype.card I:ℝ)⁻¹*(U.card:ℝ)*((1-ENNReal.ofReal α).toReal*
    (ENNReal.ofReal ((1-f)*β)).toReal)≤_ at hR
  rw [ht,ENNReal.toReal_ofReal hβF] at hR
  have hN : (Fintype.card I:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'
  have he : (Fintype.card I:ℝ)⁻¹*(U.card:ℝ)=1-(seen.card:ℝ)/Fintype.card I := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ seen)
    rw [Finset.card_univ] at hc
    have hcard : (U.card:ℝ)+(seen.card:ℝ)=Fintype.card I := by exact_mod_cast hc
    field_simp [hN]
    linarith
  apply le_trans _ hR
  rw [← he]
  have hbase : β*(1-ω)≤(1-α)*((1-f)*β) := by
    have hm := mul_nonneg hα0 hf0
    have hh := mul_le_mul_of_nonneg_right (show 1-ω≤(1-α)*(1-f) by change α+f≤ω at hω; nlinarith) hb
    nlinarith
  convert mul_le_mul_of_nonneg_left hbase (by positivity : 0≤(Fintype.card I:ℝ)⁻¹*(U.card:ℝ)) using 1; ring

omit [Nonempty I] in
theorem current_offline_exposed_count {D Ω Q R O : Type*}
    [DecidableEq I] [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace R] [MeasurableSpace O] {N : ℕ}
    (A : Algorithm (D × Ω) Q R O) (j : Fin N → I) (seed : Ω) (data : D)
    (oracle : Q → R) (pick : Q → Option I) (hN : A.queryCount oracle (data,seed)=N) :
    (exposedThroughOffline A j seed data oracle pick).card≤2*N := by
  have hh := exposedThroughOffline_charged A j seed data oracle pick
  rw [hN,← Nat.cast_add] at hh
  have hn : (exposedThroughOffline A j seed data oracle pick).card≤N+N := by exact_mod_cast hh
  omega

end DiffusionLower.CurrentManuscript
