import SqrtDiffusion.Published20261204.UncutCCDRRow
import SqrtDiffusion.Digestion.CountedProgram
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpAuxiliary

/-! Same-clock uncapped CCDR chain. Independent row tapes use the actual
countable Poisson streams; the score tree remains finite on each tape. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Digestion
open scoped ENNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

abbrev TrueUncutTape (d k : ℕ) :=
  EuclideanSpace ℝ (Fin d) × (Fin k → UncutRowTape d)

def trueUncutTapeLaw (d k : ℕ) : Measure (TrueUncutTape d k) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    (Measure.pi (fun _ : Fin k => uncutRowTapeLaw d))

instance trueUncutTapeLaw_probability (d k : ℕ) :
    IsProbabilityMeasure (trueUncutTapeLaw d k) := by
  unfold trueUncutTapeLaw
  infer_instance

def trueUncutRows (clock : ℕ → ℝ × ℝ) :
    (n j : ℕ) → V → (Fin n → UncutRowTape d) → ScoreProgram (Fin d) V
  | 0,_,y,_ => .done y
  | n+1,j,y,w => (uncutRowProgram (clock j).1 (clock j).2 y (w 0)).bind
      fun x => trueUncutRows clock n (j+1) x (fun i => w i.succ)

def trueUncutStep (clock : ℕ → ℝ × ℝ) (score : ℝ → V → V)
    (i : ℕ) (y : V) (w : UncutRowTape d) : V :=
  (ScoreProgram.run score (uncutRowProgram (clock i).1 (clock i).2 y w)).1

theorem trueUncutRows_run (clock : ℕ → ℝ × ℝ) (score : ℝ → V → V)
    (n j : ℕ) (y : V) (w : Fin n → UncutRowTape d) :
    (ScoreProgram.run score (trueUncutRows clock n j y w)).1 =
      timedTapeRead (trueUncutStep clock score) n j y w := by
  induction n generalizing j y with
  | zero => rfl
  | succ n ih =>
    simp only [trueUncutRows,run_bind,timedTapeRead,ih,trueUncutStep]

def trueUncutCountedSampler (d k : ℕ) (uInit : ℝ) (clock : ℕ → ℝ × ℝ) : CountedSampler d where
  Tape := TrueUncutTape d k
  tapeMeasurable := inferInstance
  tapeLaw := trueUncutTapeLaw d k
  tapeProbability := inferInstance
  program w := trueUncutRows clock k 0 (Oracle.noiseScale uInit • w.1) w.2
  measurableOutput := by
    intro score hs
    simp_rw [trueUncutRows_run]
    exact (measurable_timedTapeRead (trueUncutStep clock score)
      (fun i => uncutRowProgram_joint_measurable score hs (clock i)) k 0).comp
      (((measurable_const_smul _).comp measurable_fst).prodMk measurable_snd)

theorem trueUncutCountedSampler_outputLaw (d k : ℕ) (uInit : ℝ) (clock : ℕ → ℝ × ℝ)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    (trueUncutCountedSampler d k uInit clock).outputLaw score =
      uncutPhysicalFORSEndpoint score uInit clock k := by
  let T := trueUncutStep clock score
  have hT (j : ℕ) : Measurable (Function.uncurry (T j)) :=
    uncutRowProgram_joint_measurable score hs (clock j)
  let K : ℕ → Kernel V[d] V[d] := fun j =>
    seededReadout (uncutRowTapeLaw d) (Function.uncurry (T j)) (hT j)
  have hK (j : ℕ) (y : V[d]) : K j y = (uncutRowTapeLaw d).map (T j y) :=
    seededReadout_apply (uncutRowTapeLaw d) _ (hT j) y
  change (trueUncutTapeLaw d k).map (fun w =>
    (ScoreProgram.run score (trueUncutRows clock k 0 (Oracle.noiseScale uInit • w.1) w.2)).1) = _
  simp_rw [trueUncutRows_run]
  refine (init_timedTapeRead_law T hT (uncutRowTapeLaw d) K hK
    (stdGaussian V[d]) (fun y => Oracle.noiseScale uInit • y) (measurable_const_smul _) k).trans ?_
  change rejectionEndpointLaw (physicalGaussianStart d uInit) (fun j => K j) k =
    rejectionEndpointLaw (physicalGaussianStart d uInit) (fun j => uncutPhysicalFORSRow score (clock j)) k
  exact congrArg (fun R => rejectionEndpointLaw (physicalGaussianStart d uInit) R k)
    (funext fun j => funext fun y => (hK j y).trans (uncutRowProgram_outputLaw score hs (clock j) y))

/-- Physical score-queried chain with the actual initial Gaussian and
exact arbitrary monotone clock. This is the reusable bridge for the
printed Appendix L.2 numerical ledger, without a legacy calibration
hypothesis or a manufactured comparison measure. -/
theorem trueUncutCountedSampler_KL_from_local (d k : ℕ)
    (π : Measure (V[d])) [IsProbabilityMeasure π]
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (c : ℕ → ℝ) (hc : ∀ j, c j ≤ c (j+1)) :
    klDiv (Oracle.physicalOutputLaw π (c k))
        ((trueUncutCountedSampler d k (c 0) (fun j => (c j,c (j+1)))).outputLaw score) ≤
      klDiv (Oracle.physicalOutputLaw π (c 0)) (physicalGaussianStart d (c 0))+
        ∑ j ∈ Finset.range k, heatRowKL π score hs (c j,c (j+1)) := by
  rw [trueUncutCountedSampler_outputLaw d k (c 0) (fun j => (c j,c (j+1))) score hs]
  exact uncutPhysicalFORSEndpoint_KL_from_local π score hs c hc k

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def paperUncutCountedSampler (X : PaperPhysicalInput d) (C : ℝ) : CountedSampler d :=
  trueUncutCountedSampler d (X.paperFORSCount C) X.a (X.paperFORSClock C)

theorem paperUncutCountedSampler_outputLaw (X : PaperPhysicalInput d) (C : ℝ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) :
    (X.paperUncutCountedSampler C).outputLaw score = X.paperFORSUncut C score :=
  trueUncutCountedSampler_outputLaw d (X.paperFORSCount C) X.a (X.paperFORSClock C) score hs

/-- The exact uncapped paid chain has the sharper original physical
clock-time score coefficient. This does not use a finite rejection
approximation or the KL comparison between two capped rows. -/
theorem paperUncutCountedSampler_KL_sharp_time (X : PaperPhysicalInput d)
    (π : Measure V) [IsProbabilityMeasure π]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ π.support ≤ X.ds)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u)*forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2)) :
    let C := auxiliaryFORSPhysicalMesh
    klDiv (gaussianVarianceTarget π X.δ) ((X.paperUncutCountedSampler C).outputLaw score) ≤
      ENNReal.ofReal ((2+8*physicalFORSKLAbsoluteConstant)*(X.ξ^2+X.T*εsc^2)) := by
  intro C
  let A := sourceNumericalMesh
  let M := physicalFORSKLAbsoluteConstant
  let k := X.paperFORSCount C
  let G := X.forsReserve A
  let τ := X.forsLocalFailure A
  let charge := X.localPhysicalScoreCharge π score k
  have hA : 0≤A := by dsimp only [A,sourceNumericalMesh]; positivity
  have hM : 0≤M := physicalFORSKLAbsoluteConstant_nonneg
  have hT := X.fors_horizon_pos
  have hX := sq_nonneg X.ξ
  have hE := mul_nonneg hT.le (sq_nonneg εsc)
  obtain ⟨hG,hK,hτ,_,hKτ,_,_⟩ := X.fors_schedule_valid hA
  have hG' : 1≤G := hG
  have hk : 0<k := hK
  have hτ0 : 0≤τ := hτ.le
  have ht : (k:ℝ)*τ ≤ X.ξ^2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k : (k:ℝ) ≤ ((k+1:ℕ):ℝ)) hτ0).trans hKτ
  have hrow := paperKL_approximate_rows hA paperKL_exact_clip X π hm hd score hs εsc hraw
  have hsumRaw := X.fors_two_neighbor_score_charge (G:=G) hG'
    (fun u => (forsRawLoss π score u).toReal)
    (e:=εsc) (fun u hu=>(X.fors_raw_score_contract π score εsc hraw u hu).2)
  have hsum : (∑ i ∈ Finset.range k, charge i) ≤ 8*X.T*εsc^2 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact hsumRaw
  have hcharge (i : ℕ) : 0≤charge i := X.localPhysicalScoreCharge_nonneg π score hG' i
  have hbudget : (∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i)) ≤
      ENNReal.ofReal (M*(X.ξ^2+8*X.T*εsc^2)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal (M*(τ+charge i)) :=
        Finset.sum_le_sum fun i hi => hrow i (Finset.mem_range.mp hi)
      _ = ENNReal.ofReal (M*((k:ℝ)*τ+∑ i ∈ Finset.range k,charge i)) := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg hM (add_nonneg hτ0 (hcharge i))),
          ←Finset.mul_sum,Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add ht hsum) hM)
  rw [X.paperUncutCountedSampler_outputLaw C score hs]
  have heq : X.paperFORSUncut C score =
      uncutPhysicalFORSEndpoint score X.a (X.forsPaidClock k) k := by
    unfold paperFORSUncut
    rw [show X.paperFORSClock C = X.forsPaidClock k from funext (X.paperFORSClock_eq_paidClock C)]
  have H := X.forsUncutKL_le_sum_local π hm score hs hk
  rw [← heq] at H
  refine (H.trans (add_le_add (le_refl _) hbudget)).trans ?_
  have hb : 0 ≤ M*(X.ξ^2+8*X.T*εsc^2) :=
    mul_nonneg hM (add_nonneg hX
      (mul_nonneg (mul_nonneg (by norm_num) hT.le) (sq_nonneg εsc)))
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ X.ξ^2/2) hb]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [hX,hE,mul_nonneg hM hX]

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
