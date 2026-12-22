import DiffusionLower.Revision20261203.PreprocessingSineMaskedOracle
import DiffusionLower.Revision20261203.PreprocessingFreshTest
import DiffusionLower.Revision20261203.PreprocessingLabeledFreshNative

/-! A genuine fresh execution with the actual clipped finite-frequency
score. Freeze the offline history and online seed: the blind reference
test has exactly zero mean and the first disagreement is charged to
the true fresh query count, not the reference count. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2700000

variable {r k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def sineLatentSignedTest (F : Fin k → ℝ) (δ : ℝ) (U : Finset (Orthant r))
    (books : SineBooks r k) (p : SineReply r) : ℝ :=
  sineSignedTest (fun i => (books i).1) (fun i => F (books i).2) δ U p

theorem sineLatentSignedTest_joint_measurable (F : Fin k → ℝ) (δ : ℝ) (U : Finset (Orthant r)) :
    Measurable (fun p : SineBooks r k × SineReply r => sineLatentSignedTest F δ U p.1 p.2) := by
  classical
  let W := SineBooks r k × SineReply r
  let f : W → ℝ := fun p => sineLatentSignedTest F δ U p.1 p.2
  let a := fun j : Orthant r => fun p : W => orthantSign (p.1 j).1
  let b := fun j : Orthant r => fun p : W => F (p.1 j).2
  let g := fun j => fun p : W =>
    if trueOrthant p.2.1=j then a j p*sin (b j p*p.2.2/(1+δ)) else 0
  have hEq : f=fun p => ∑ j∈U, g j p := by
    funext p
    by_cases hp : trueOrthant p.2.1∈U
    · rw [Finset.sum_eq_single_of_mem _ hp]
      · simp [f,g,a,b,sineLatentSignedTest,sineSignedTest,hp]
      · intro j _ hj
        simp [g,Ne.symm hj]
    · simp only [f,sineLatentSignedTest,sineSignedTest,ite_eq_right hp]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      simp [g,show trueOrthant p.2.1≠j from fun E => hp (E.symm ▸ hj)]
  change Measurable f
  rw [hEq]
  apply Finset.measurable_sum
  intro j _
  have hj : Measurable (fun p : W => p.1 j) := (measurable_pi_apply j).comp measurable_fst
  have ha : Measurable (a j) := (measurable_of_countable orthantSign).comp (measurable_fst.comp hj)
  have hb : Measurable (b j) := (measurable_of_countable F).comp (measurable_snd.comp hj)
  have hc : Measurable (fun p : W => p.2.2) := measurable_snd.comp measurable_snd
  have hE : MeasurableSet {p : W | trueOrthant p.2.1=j} :=
    (measurableSet_trueOrthant_fiber j).preimage (measurable_fst.comp measurable_snd)
  exact (ha.mul (continuous_sin.measurable.comp ((hb.mul hc).div_const (1+δ)))).ite hE measurable_const

theorem actual_sine_fresh_signed_count_one_history
    (A : Algorithm Ω (SineQuery r) (SineReply r) (SineReply r)) (seed : Ω)
    (X : SineBooks r k) (seen : Finset (Orthant r)) (δ h T : ℝ)
    {lo hi M B : ℝ} (hLo : 0<lo) (hHi : 0<hi) (hM : 0<M) (hB : 1<B)
    (hSep : hi<B*lo) (hk : 0<k) :
    let μ := Measure.pi (fun _ : Orthant r => sineParameterLaw k)
    let hid := fun Y : SineBooks r k =>
      sineMaskedSplitScore h T lo hi M B Finset.univ (keepExposed seen X Y)
    let cost := ∫⁻ Y, A.queryCount (hid Y) seed ∂μ
    cost≠∞ →
    (∫ Y, sineLatentSignedTest (fun i => M*B^(i:ℕ)) δ (Finset.univ \ seen)
        Y (A.result (hid Y) seed) ∂μ)≤2*(6*(k:ℝ≥0∞)⁻¹*cost).toReal := by
  classical
  intro μ hid cost hFinite
  let _ := sineParameterLaw_probability hk
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let ref := sineMaskedSplitScore h T lo hi M B seen X
  let W := sineHiddenWindow (r:=r) (k:=k) lo hi M B seen
  let Z : Set (SineBooks r k) := {Y | ∃ i, A.Active ref seed i ∧ A.nthQuery ref seed i∈W Y}
  let U := Finset.univ \ seen
  let F : Fin k → ℝ := fun i => M*B^(i:ℕ)
  let test := sineLatentSignedTest F δ U
  have hKept : Measurable (keepExposed seen X : SineBooks r k → SineBooks r k) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j∈seen
    · simpa only [keepExposed,ite_eq_left hj] using (measurable_const (a:=X j) :
        Measurable (fun _ : SineBooks r k => X j))
    · simpa only [keepExposed,ite_eq_right hj] using (measurable_pi_apply j)
  have hO : Measurable (fun p : SineBooks r k × SineQuery r => hid p.1 p.2) := by
    let g : SineBooks r k × SineQuery r → SineBooks r k × SineQuery r :=
      Prod.map (keepExposed seen X) id
    let c : SineBooks r k × SineQuery r → SineReply r := fun p =>
      sineMaskedSplitScore h T lo hi M B Finset.univ p.1 p.2
    have hc : Measurable c := sineMaskedSplitScore_joint_measurable h T lo hi M B _
    change Measurable (c ∘ g)
    exact hc.comp (hKept.prodMap measurable_id)
  let o := fun Y : SineBooks r k => A.result (hid Y) seed
  have ho : Measurable o := by
    let g : SineBooks r k → SineBooks r k × Ω := fun Y => (Y,seed)
    have hg : Measurable g := measurable_id.prodMk measurable_const
    let f : SineBooks r k × Ω → SineReply r := fun p => A.result (hid p.1) p.2
    have hf : Measurable f := A.measurable_result hO
    change Measurable (f ∘ g)
    exact hf.comp hg
  have hcost : Measurable (fun Y => A.queryCount (hid Y) seed) := by
    let g : SineBooks r k → SineBooks r k × Ω := fun Y => (Y,seed)
    have hg : Measurable g := measurable_id.prodMk measurable_const
    let f : SineBooks r k × Ω → ℝ≥0∞ := fun p => A.queryCount (hid p.1) p.2
    have hf : Measurable f := measurable_family_query_count A hid hO
    change Measurable (f ∘ g)
    exact hf.comp hg
  have hMeas (q : SineQuery r) : MeasurableSet {Y : SineBooks r k | q∈W Y} := MeasurableSet.of_discrete
  have hZ : MeasurableSet Z := MeasurableSet.of_discrete
  have hAgree (Y : SineBooks r k) (q : SineQuery r) (hq : q∉W Y) : hid Y q=ref q :=
    sine_masked_agrees_away_from_visibility hLo hHi h T M B seen X Y q hq
  have hBound : μ Z ≤ 6*(k:ℝ≥0∞)⁻¹*cost :=
    fresh_disagreement_le_six_visibility_times_true_cost A seed μ ref hid W hMeas hAgree
      (sine_hiddenWindow_probability hLo hM hB hSep hk seen) hcost le_rfl
  let R := A.result ref seed
  let g : SineBooks r k × SineReply r → ℝ := fun p => test p.1 p.2
  have hg : Measurable g := sineLatentSignedTest_joint_measurable F δ U
  have hTest (Y : SineBooks r k) (x : SineReply r) : |test Y x|≤1 :=
    sineSignedTest_abs_le_one _ _ _ _ _
  have H := bounded_signed_test_same_off_event μ (fun Y => test Y (o Y)) (fun Y => test Y R)
    (hg.comp (measurable_id.prodMk ho)) (hg.comp (measurable_id.prodMk measurable_const))
    (fun Y => hTest Y _) (fun Y => hTest Y _) hZ
    (fun Y hy => by rw [show o Y=R from
      public_reference_result_eq_when_no_hit A seed ref (hid Y) (W Y) (hAgree Y) hy])
  have hZero : (∫ Y, test Y R ∂μ)=0 := sineSignedTest_iid_blind_mean hk F δ U R
  rw [hZero,sub_zero] at H
  have hk0 : (k:ℝ≥0∞)≠0 := by exact_mod_cast hk.ne'
  have hTop : 6*(k:ℝ≥0∞)⁻¹*cost≠∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr hk0)) hFinite
  exact ((le_abs_self _).trans H).trans (mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hTop).2 hBound) (by norm_num))

end
end DiffusionLower.Revision20261203
