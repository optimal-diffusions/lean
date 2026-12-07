import SqrtDiffusion.Algorithm.Execution.CorrectorStoredLocalSquare

/-! Explicit continuous measurable envelopes for every actual finite stored selector. -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ} (hJ : 2≤J) (s h : ℝ)
local notation "E" => EuclideanSpace ℝ ι

def coarseEnvelope (values : CoarseArray J ι) (u : ℝ) : ℝ :=
  ∑ i : Fin J, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
    (directCoarseEndpoint J s h i.succ) (values i) u‖

def correctionEnvelope (stored : CorrectorStored J ι) (u : ℝ) : ℝ :=
  stored.elim (fun v => match v with
    | none => 0
    | some values => ‖lobattoInterpolate hJ s (s+h) values u‖)
    (fun v => match v with | none => 0 | some values => coarseEnvelope hJ s h values u)

def storedDerivativeEnvelope (m : E) (stored : CorrectorStored J ι) (u : ℝ) : ℝ :=
  Real.exp (u-s)*‖m‖ + correctionEnvelope hJ s h stored u

theorem coarseEnvelope_nonneg (values : CoarseArray J ι) (u : ℝ) :
    0≤coarseEnvelope hJ s h values u := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem norm_coarseSelectedCorrection_le_envelope (values : CoarseArray J ι) (u : ℝ) :
    ‖coarseSelectedCorrection hJ s h values u‖≤coarseEnvelope hJ s h values u := by
  unfold coarseSelectedCorrection
  split_ifs
  · exact Finset.single_le_sum (fun (i : Fin J) _ =>
      norm_nonneg (lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (values i) u))
      (Finset.mem_univ (⟨J-1,by omega⟩ : Fin J))
  · unfold correctorPanelSum coarseEnvelope
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    · simp

theorem correctionEnvelope_nonneg (stored : CorrectorStored J ι) (u : ℝ) :
    0≤correctionEnvelope hJ s h stored u := by
  rcases stored with p | p <;> cases p
  · exact le_rfl
  · exact norm_nonneg _
  · exact le_rfl
  · exact coarseEnvelope_nonneg hJ s h _ u

theorem storedDerivativeEnvelope_nonneg (m : E) (stored : CorrectorStored J ι) (u : ℝ) :
    0≤storedDerivativeEnvelope hJ s h m stored u :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (correctionEnvelope_nonneg hJ s h stored u)

theorem norm_correctorStoredDerivative_le_envelope (m : E) (stored : CorrectorStored J ι) (u : ℝ) :
    ‖correctorStoredDerivative hJ s h m stored u‖≤storedDerivativeEnvelope hJ s h m stored u := by
  have he : ‖Real.exp (u-s) • m‖=Real.exp (u-s)*‖m‖ := by
    simp [norm_smul,Real.norm_eq_abs]
  rcases stored with p | p <;> cases p
  · simp [correctorStoredDerivative,fineStoredDerivative,storedDerivativeEnvelope,correctionEnvelope,he]
  · exact (norm_add_le _ _).trans (add_le_add (le_of_eq he) le_rfl)
  · simp [correctorStoredDerivative,coarseStoredDerivative,storedDerivativeEnvelope,correctionEnvelope,he]
  · exact (norm_add_le _ _).trans (add_le_add (le_of_eq he)
      (norm_coarseSelectedCorrection_le_envelope hJ s h _ u))

theorem continuous_coarseEnvelope (values : CoarseArray J ι) :
    Continuous (coarseEnvelope hJ s h values) :=
  continuous_finsetSum _ (fun _ _ => (continuous_lobattoInterpolate hJ _ _ _).norm)

theorem continuous_storedDerivativeEnvelope (m : E) (stored : CorrectorStored J ι) :
    Continuous (storedDerivativeEnvelope hJ s h m stored) := by
  apply ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul continuous_const).add
  rcases stored with p | p <;> cases p
  · exact continuous_const
  · exact (continuous_lobattoInterpolate hJ _ _ _).norm
  · exact continuous_const
  · exact continuous_coarseEnvelope hJ s h _

variable {A : Type*} [MeasurableSpace A]
theorem measurable_coarseEnvelope_joint {values : A → CoarseArray J ι} {u : A → ℝ}
    (hv : Measurable values) (hu : Measurable u) :
    Measurable (fun a => coarseEnvelope hJ s h (values a) (u a)) :=
  Finset.measurable_sum _ (fun i _ =>
    (measurable_lobattoInterpolate_joint hJ _ _ ((measurable_pi_apply i).comp hv) hu).norm)

theorem measurable_correctionEnvelope_joint {stored : A → CorrectorStored J ι} {u : A → ℝ}
    (hp : Measurable stored) (hu : Measurable u) :
    Measurable (fun a => correctionEnvelope hJ s h (stored a) (u a)) := by
  have hf : Measurable (fun p : FineStored J ι × ℝ => match p.1 with
      | none => (0 : ℝ) | some v => ‖lobattoInterpolate hJ s (s+h) v p.2‖) := by
    have hx := measurable_sumElim_parameter
      (measurable_lobattoInterpolate_joint (ι := ι) hJ s (s+h) measurable_fst measurable_snd).norm
      (measurable_const : Measurable (fun _ : PUnit × ℝ => (0 : ℝ)))
      ((fineStoredMeasurableEquiv J).measurable.comp measurable_fst) measurable_snd
    convert hx using 1
    funext p
    dsimp only [Function.comp_def]
    cases p.1 <;> rfl
  have hc : Measurable (fun p : CoarseStored J ι × ℝ => match p.1 with
      | none => (0 : ℝ) | some v => coarseEnvelope hJ s h v p.2) := by
    have hx := measurable_sumElim_parameter
      (measurable_coarseEnvelope_joint (ι := ι) hJ s h measurable_fst measurable_snd)
      (measurable_const : Measurable (fun _ : PUnit × ℝ => (0 : ℝ)))
      ((coarseStoredMeasurableEquiv J).measurable.comp measurable_fst) measurable_snd
    convert hx using 1
    funext p
    dsimp only [Function.comp_def]
    cases p.1 <;> rfl
  exact measurable_sumElim_parameter hf hc hp hu

theorem measurable_storedDerivativeEnvelope_joint {m : A → E}
    {stored : A → CorrectorStored J ι} {u : A → ℝ}
    (hm : Measurable m) (hp : Measurable stored) (hu : Measurable u) :
    Measurable (fun a => storedDerivativeEnvelope hJ s h (m a) (stored a) (u a)) :=
  ((hu.sub_const s).exp.mul hm.norm).add (measurable_correctionEnvelope_joint hJ s h hp hu)

def retardedEnvelope (eta : ℝ) (m : E) (stored : CorrectorStored J ι) (tau : ℝ) : ℝ :=
  Real.exp (eta*tau)*storedDerivativeEnvelope hJ s h m stored (s+(1-eta)*tau)

theorem retardedEnvelope_nonneg (eta : ℝ) (m : E) (stored : CorrectorStored J ι) (tau : ℝ) :
    0≤retardedEnvelope hJ s h eta m stored tau :=
  mul_nonneg (Real.exp_pos _).le (storedDerivativeEnvelope_nonneg hJ s h m stored _)

theorem norm_retardedMean_le_envelope (eta : ℝ) (m : E) (stored : CorrectorStored J ι) (tau : ℝ) :
    ‖retardedMean hJ s h eta m stored tau‖≤retardedEnvelope hJ s h eta m stored tau := by
  simp only [retardedMean,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),retardedEnvelope]
  exact mul_le_mul_of_nonneg_left (norm_correctorStoredDerivative_le_envelope hJ s h m stored _) (Real.exp_pos _).le

theorem continuous_retardedEnvelope (eta : ℝ) (m : E) (stored : CorrectorStored J ι) :
    Continuous (retardedEnvelope hJ s h eta m stored) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_storedDerivativeEnvelope hJ s h m stored).comp (by fun_prop))

theorem measurable_retardedEnvelope_joint (eta : ℝ) {m : A → E}
    {stored : A → CorrectorStored J ι} {tau : A → ℝ}
    (hm : Measurable m) (hp : Measurable stored) (ht : Measurable tau) :
    Measurable (fun a => retardedEnvelope hJ s h eta (m a) (stored a) (tau a)) :=
  (ht.const_mul eta).exp.mul (measurable_storedDerivativeEnvelope_joint hJ s h hm hp
    ((ht.const_mul (1-eta)).const_add s))

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
