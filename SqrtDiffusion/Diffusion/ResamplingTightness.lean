import SqrtDiffusion.Diffusion.ResamplingCoefficientMoments

/-! # Uniform path tightness of the actual resampling interpolations

The original path is decomposed into four actual terms. The posterior term
uses its partial-sum maximum, never a sum of posterior fluctuation norms.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E

/-- A deterministic bound on arbitrary raw continuous base paths, not only zero-start paths. -/
theorem resamplingInterpolationPath_norm_le (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (h : History (2^n)) {A : ℝ}
    (hM : ∀ k : Fin (2^n+1),‖finitePartialSum (resamplingCenteredIncrement prior eta hab.le n) k h‖≤A) :
    ‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖≤
      ‖(recordedBase (2^n) h).1‖+resamplingMeanVariation prior eta hab.le n h+A+
        2*Real.sqrt (2*eta)*‖resamplingBasePath (2^n) h‖ := by
  have hA : 0≤A := by simpa using hM 0
  have hV := resamplingMeanVariation_nonneg prior eta hab.le n h
  have hd : 0<dyadicMeshWidth a b n := div_pos (sub_pos.mpr hab) (by positivity)
  have hN : (2^n : ℕ)*dyadicMeshWidth a b n=b-a := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_dyadicMeshWidth a b n
  have hb := resamplingNoiseCoefficient_bounds heta hd
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [resamplingInterpolationPath_centered prior]
  have hm : ‖cellInterpolationValue a (dyadicMeshWidth a b n)
      (fun i => resamplingMeanStep prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h) t.val‖≤
      resamplingMeanVariation prior eta hab.le n h := norm_cellInterpolationValue_le_sum _ _ _ _
  have hpost : ‖cellInterpolationValue a (dyadicMeshWidth a b n)
      (fun i => resamplingPosteriorStep prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h) t.val‖≤A := by
    apply norm_cellInterpolationValue_le hd (pow_pos (by omega) n)
    · intro k
      change ‖finitePartialSum (resamplingCenteredIncrement prior eta hab.le n) k h‖≤A
      exact hM k
    · rw [hN]
      exact ⟨t.2.1,by linarith [t.2.2]⟩
  have hB : ‖resamplingNoiseCoefficient eta (dyadicMeshWidth a b n) •
      ((recordedBase (2^n) h).2 t-(recordedBase (2^n) h).2 ⟨a,le_rfl,hab.le⟩)‖≤
      2*Real.sqrt (2*eta)*‖resamplingBasePath (2^n) h‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.1]
    calc
      _ ≤ resamplingNoiseCoefficient eta (dyadicMeshWidth a b n)*
          (‖(recordedBase (2^n) h).2 t‖+‖(recordedBase (2^n) h).2 ⟨a,le_rfl,hab.le⟩‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb.1
      _ ≤ Real.sqrt (2*eta)*(‖resamplingBasePath (2^n) h‖+‖resamplingBasePath (2^n) h‖) := by
        gcongr
        · exact hb.2
        · exact (recordedBase (2^n) h).2.norm_coe_le_norm t
        · exact (recordedBase (2^n) h).2.norm_coe_le_norm _
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hm)) hpost)) hB)

/-- The full path exit has a literal four-event cover on the original experiment. -/
theorem resamplingPathExit_subset (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (R : ℝ) :
    {h : History (2^n) | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} ⊆
      ({h | R/4<‖(recordedBase (2^n) h).1‖} ∪ {h | R/4<resamplingMeanVariation prior eta hab.le n h}) ∪
      (finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) (R/4) ∪
        {h | R/4<2*Real.sqrt (2*eta)*‖resamplingBasePath (2^n) h‖}) := by
  intro h hexit
  by_cases h0 : R/4<‖(recordedBase (2^n) h).1‖
  · exact Or.inl (Or.inl h0)
  by_cases h1 : R/4<resamplingMeanVariation prior eta hab.le n h
  · exact Or.inl (Or.inr h1)
  by_cases h2 : h∈finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) (R/4)
  · exact Or.inr (Or.inl h2)
  by_cases h3 : R/4<2*Real.sqrt (2*eta)*‖resamplingBasePath (2^n) h‖
  · exact Or.inr (Or.inr h3)
  have hM (k : Fin (2^n+1)) : ‖finitePartialSum (resamplingCenteredIncrement prior eta hab.le n) k h‖≤R/4 :=
    le_of_lt (lt_of_not_ge (fun hk => h2 ⟨k,hk⟩))
  have hp := resamplingInterpolationPath_norm_le prior eta heta hab n h hM
  have h0' := le_of_not_gt h0
  have h1' := le_of_not_gt h1
  have h3' := le_of_not_gt h3
  change R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖ at hexit
  linarith

private theorem probability_strict_le_integral_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hi : Integrable f P)
    (hn : ∀ ω,0≤f ω) {lambda : ℝ} (hlambda : 0<lambda) :
    P.real {ω | lambda<f ω}≤(∫ ω,f ω ∂P)/lambda := by
  have hb := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi lambda
  have hs : {ω | lambda<f ω}⊆{ω | lambda≤f ω} := by
    intro ω hω
    exact (show lambda<f ω from hω).le
  apply (measureReal_mono hs).trans
  apply (le_div_iff₀ hlambda).mpr
  simpa only [mul_comm] using hb

/-- Fixed first-moment contributions to the uniform tail bound. -/
def resamplingTightnessFirstBudget (eta : ℝ) (hab : a≤b) (D : ℝ) : ℝ :=
  Real.sqrt (2*Real.exp (2*a)*D+2*Fintype.card ι)+resamplingMeanVariationBudget (ι := ι) eta a b D+
    2*Real.sqrt (2*eta)*(∫ w : VectorPath a b ι,‖w‖ ∂vectorPathLaw hab ι)

def resamplingTightnessSecondBudget (eta a b : ℝ) : ℝ :=
  (b-a)^2*(Real.exp (b-a)+eta)^2*Fintype.card ι

theorem resamplingTightnessFirstBudget_nonneg {eta D : ℝ} (heta : 0≤eta)
    (hD : 0≤D) (hab : a≤b) : 0≤resamplingTightnessFirstBudget (ι := ι) eta hab D := by
  have hb : 0≤∫ w : VectorPath a b ι,‖w‖ ∂vectorPathLaw hab ι :=
    integral_nonneg (fun _ => norm_nonneg _)
  unfold resamplingTightnessFirstBudget
  positivity [resamplingMeanVariationBudget_nonneg (ι := ι) heta hD hab,hb]

theorem resamplingTightnessSecondBudget_nonneg (eta a b : ℝ) :
    0≤resamplingTightnessSecondBudget (ι := ι) eta a b := by
  unfold resamplingTightnessSecondBudget
  positivity

theorem measurableSet_resamplingPathExit (eta : ℝ) (hab : a≤b) (n : ℕ) (R : ℝ) :
    MeasurableSet {h : History (2^n) | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n)
      hab (dyadicResamplingTimes hab n) h‖} :=
  measurableSet_lt measurable_const (measurable_resamplingInterpolationPath _ _ _ _).norm

/-- Explicit uniform tail bound on the actual varying original experiments. -/
theorem resamplingPathExit_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) {R : ℝ} (hR : 0<R) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖}≤
      4*resamplingTightnessFirstBudget (ι := ι) eta hab.le D/R+
        16*resamplingTightnessSecondBudget (ι := ι) eta a b/R^2 := by
  let P := dyadicResamplingHistoryLaw prior eta hab.le n (2^n)
  let : IsProbabilityMeasure P := by dsimp [P,dyadicResamplingHistoryLaw]; infer_instance
  let A0 : Set (History (2^n)) := {h | R/4<‖(recordedBase (2^n) h).1‖}
  let A1 : Set (History (2^n)) := {h | R/4<resamplingMeanVariation prior eta hab.le n h}
  let A2 := finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) (R/4)
  let A3 : Set (History (2^n)) := {h | R/4<2*Real.sqrt (2*eta)*‖resamplingBasePath (2^n) h‖}
  have hR4 : 0<R/4 := by positivity
  have hprior := memLp_prior_of_nn_moment prior hm
  have hz : Integrable (fun h : History (2^n) => ‖(recordedBase (2^n) h).1‖) P :=
    ((memLp_resamplingNodeState prior hprior eta heta hab n 0).integrable (by norm_num)).norm
  have h0 : P.real A0≤Real.sqrt (2*Real.exp (2*a)*D+2*Fintype.card ι)/(R/4) :=
    (probability_strict_le_integral_div hz (fun _ => norm_nonneg _) hR4).trans
      (div_le_div_of_nonneg_right (integral_resamplingInitial_norm_le prior hD hm eta hab.le n) hR4.le)
  have h1 : P.real A1≤resamplingMeanVariationBudget (ι := ι) eta a b D/(R/4) :=
    (probability_strict_le_integral_div (integrable_resamplingMeanVariation prior hD hm eta heta hab n)
      (resamplingMeanVariation_nonneg prior eta hab.le n) hR4).trans
      (div_le_div_of_nonneg_right (integral_resamplingMeanVariation_le prior hD hm eta heta hab n) hR4.le)
  have h2 : P.real A2≤resamplingTightnessSecondBudget (ι := ι) eta a b/(R/4)^2 := by
    apply (resamplingMaximum_probability_le_mesh prior eta heta hab n hR4).trans
    unfold resamplingTightnessSecondBudget
    have hd : dyadicMeshWidth a b n≤b-a :=
      div_le_self (sub_nonneg.mpr hab.le) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    calc
      _ ≤ (b-a)*(b-a)*(Real.exp (b-a)+eta)^2*Fintype.card ι/(R/4)^2 := by gcongr
      _ = _ := by ring
  have hpath := (memLp_resamplingBasePath prior eta hab.le n).integrable (by norm_num)
  have h3 : P.real A3≤(2*Real.sqrt (2*eta)*
      (∫ w : VectorPath a b ι,‖w‖ ∂vectorPathLaw hab.le ι))/(R/4) := by
    apply (probability_strict_le_integral_div (hpath.norm.const_mul (2*Real.sqrt (2*eta)))
      (fun _ => by positivity) hR4).trans
    apply div_le_div_of_nonneg_right _ hR4.le
    rw [integral_const_mul,integral_resamplingBasePath_norm]
  calc
    _ ≤ P.real ((A0∪A1)∪(A2∪A3)) := measureReal_mono (resamplingPathExit_subset prior eta heta hab n R)
    _ ≤ (P.real A0+P.real A1)+(P.real A2+P.real A3) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ ≤ (Real.sqrt (2*Real.exp (2*a)*D+2*Fintype.card ι)/(R/4)+
        resamplingMeanVariationBudget (ι := ι) eta a b D/(R/4))+
      (resamplingTightnessSecondBudget (ι := ι) eta a b/(R/4)^2+
        (2*Real.sqrt (2*eta)*(∫ w : VectorPath a b ι,‖w‖ ∂vectorPathLaw hab.le ι))/(R/4)) :=
      add_le_add (add_le_add h0 h1) (add_le_add h2 h3)
    _ = _ := by
      unfold resamplingTightnessFirstBudget
      field_simp
      ring

/-- Original prior L2 alone gives a radius uniformly in all finite experiments. -/
theorem resamplingInterpolation_uniformly_tight (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (eta : ℝ) (heta : 0≤eta) (hab : a<b)
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    ∃ R : ℝ,0<R ∧ ∀ n,
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
        {h | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖}≤epsilon := by
  let D := ∫ x : E,‖x‖^2 ∂prior
  have hD : 0≤D := integral_nonneg (fun _ => sq_nonneg _)
  let B1 := resamplingTightnessFirstBudget (ι := ι) eta hab.le D
  let B2 := resamplingTightnessSecondBudget (ι := ι) eta a b
  have hB1 : 0≤B1 := resamplingTightnessFirstBudget_nonneg heta hD hab.le
  have hB2 : 0≤B2 := resamplingTightnessSecondBudget_nonneg eta a b
  let B := 4*B1+16*B2
  have hB : 0≤B := by dsimp [B]; positivity
  let R := 1+B/epsilon
  have hR1 : 1≤R := by
    have hd : 0≤B/epsilon := div_nonneg hB hepsilon.le
    dsimp [R]; linarith
  have hR : 0<R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨R,hR,fun n => ?_⟩
  calc
    _ ≤ 4*B1/R+16*B2/R^2 :=
      resamplingPathExit_probability_le prior hD (prior_nn_moment_le_actual_secondMoment prior hprior) eta heta hab n hR
    _ ≤ 4*B1/R+16*B2/R := by
      gcongr
      nlinarith
    _ = B/R := by dsimp [B]; ring
    _ ≤ epsilon := by
      apply (div_le_iff₀ hR).mpr
      dsimp [R]
      field_simp
      nlinarith

/-- Exact node agreement transfers the same uniform bound to every original node. -/
theorem resamplingNodeExit_subset_pathExit (eta : ℝ) (hab : a<b) (n : ℕ) (R : ℝ) :
    {h : History (2^n) | ∃ i : Fin (2^n+1),R<‖resamplingNodeState eta (dyadicMeshWidth a b n)
      (dyadicResamplingTimes hab.le n) i h‖} ⊆
    {h | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} := by
  intro h hh
  obtain ⟨i,hi⟩ := hh
  rw [←resamplingInterpolationPath_dyadic_node hab n h i] at hi
  exact hi.trans_le (ContinuousMap.norm_coe_le_norm _ _)

end SqrtDiffusion.Diffusion
