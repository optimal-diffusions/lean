import SqrtDiffusion.Algorithm.NovemberPaperLiteralOutput
import SqrtDiffusion.Algorithm.NovemberConcretePaidCappedValue

/-! Pathwise query bound for the algorithm's own prescribed cap and the
actual cache-sharing selector/predictor/corrector oracle program. The
finite-tape law identification is established in the companion module. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.November SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Simulation.PhysicalTime
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

namespace PaperPhysicalInput
variable {d : ℕ} (X : PaperPhysicalInput d) (B : PaperUniversalPredata)
local notation "V" => EuclideanSpace ℝ (Fin d)

abbrev CorrectorSeed (k : Addr (X.N B) (X.J B)) :=
  (X.plan B (fun _ _ => 0)).Seeds X.a X.b X.η B.C (X.ε B) k

/-- Score-free program before raw replies. It uses the original cap, one
bank/cache read per live visit, the original finite paid predictor tape
and the row selected from the addressed corrector seeds. -/
def paidCappedProgram (z : V)
    (bank : ℕ → Fin (X.q B) → V) (predictor : ℕ → X.PredictorTape B)
    (corrector : ℕ → ∀ k : Addr (X.N B) (X.J B), X.CorrectorSeed B k) : ScoreProgram (Fin d) V :=
  concretePaidCapped (X.a_lt_b B) (X.N_pos B) X.η B.ca B.C (X.ε B)
    (X.hf B) X.η (X.σ B) (X.m B) (X.Jp B) (X.r B) (X.m_pos B) (X.r_fits B)
    (X.radius B) (X.M B) (startTag z) (fun y => Real.sqrt X.δ • y) bank predictor corrector

theorem query_k_one : 1 ≤ X.k B :=
  one_le_mul_of_one_le_of_one_le (by linarith only [B.C_large])
    ((by norm_num : (1:ℝ) ≤ 2).trans (X.L_gt_two B).le)

theorem query_ε_lt_quarter : X.ε B < 1/4 := by
  have hC : 2 ≤ B.C := by linarith only [B.C_large]
  have hL : 2 < X.L := X.L_gt_two B
  have hp : 4 < X.k B := by
    unfold k
    nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ X.L by linarith only [hL])]
  rw [ε, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) ((show 4 < X.k B+1 by linarith only [hp]).trans_le (Real.add_one_le_exp _))

-- This is fixed before the dimension, tolerance, or noise strength are chosen.
def paperQueryEnergyCoeff (B : PaperUniversalPredata) : ℝ :=
  B.schedule.clip^2*B.schedule.source.step

def paperQueryCorrectorCoeff (B : PaperUniversalPredata) : ℝ :=
  B.C*(2+Real.log (B.C*(1+paperQueryEnergyCoeff B)))

def paperQueryLocalCoeff (B : PaperUniversalPredata) : ℝ :=
  max 1 (2+(B.C+1)*paperQueryCorrectorCoeff B+
    B.C*(B.C+1)*paperQueryEnergyCoeff B*(paperQueryCorrectorCoeff B)^2)

def paperLiteralQueryConstant (B : PaperUniversalPredata) : ℝ :=
  6*(paperQueryReserve B.schedule.capCoeff (paperQueryLocalCoeff B) B.C B.schedule.source.step)^5 *
    (1+paperPredictorCubic B.CJ B.Cr B.Cm)

theorem paperLiteralQueryConstant_pos (B : PaperUniversalPredata) :
    0 < paperLiteralQueryConstant B := by
  have h : 0 < paperQueryReserve B.schedule.capCoeff (paperQueryLocalCoeff B) B.C B.schedule.source.step :=
    zero_lt_one.trans_le (le_max_left _ _)
  unfold paperLiteralQueryConstant paperPredictorCubic
  have hJ := B.J_pos
  have hr := B.r_pos
  have hm := B.m_pos
  positivity

theorem query_corrector_energy_exact (k₀ : Addr (X.N B) (X.J B)) :
    let h := gridPhysicalStep (N:=X.N B) X.a X.b k₀.2
    (X.radius B k₀)^2*h/X.η = paperQueryEnergyCoeff B/(X.k B) := by
  intro h
  have h0 : 0 < h := gridPhysicalStep_pos (X.N_pos B) (X.a_lt_b B) k₀.2
  have k0 : 0 < X.k B := zero_lt_one.trans_le (X.query_k_one B)
  have hσ : 0 < X.σ B := div_pos B.schedule.source.step_pos (by positivity)
  have heq : h = step (X.hf B) k₀.2.val := by
    unfold h gridPhysicalStep physicalLength lengthSlots PaperPhysicalInput.hf step cells
    rfl
  rw [PaperPhysicalInput.radius, mul_pow, ←heq,
    Real.sq_sqrt (mul_nonneg X.etaPos.le (div_nonneg (by positivity) h0.le))]
  unfold paperQueryEnergyCoeff PaperPhysicalInput.σ
  field_simp [ne_of_gt h0,ne_of_gt X.etaPos,ne_of_gt k0]

set_option maxHeartbeats 1300000 in
theorem query_local_allowance (k₀ : Addr (X.N B) (X.J B)) :
    let h := gridPhysicalStep (N:=X.N B) X.a X.b k₀.2
    let R := X.radius B k₀
    let p := physMomentOrder B.C R X.η h (X.ε B)
    (((X.Jp B+1)*(X.m B) : ℕ):ℝ)+(X.q B:ℝ)+
      ((B.C+1)*p+B.C*(B.C+1)*(R^2*h/X.η)*p^2) ≤
        (paperLocalVisitBudget (paperQueryLocalCoeff B) (X.k B)
          (paperPredictorCells B.CJ B.Cr B.Cm X.η) : ℝ) := by
  intro h R p
  let A := paperQueryCorrectorCoeff B
  let E := paperQueryEnergyCoeff B
  let C := B.C
  let k := X.k B
  let c := paperQueryLocalCoeff B
  have hk : 1 ≤ k := X.query_k_one B
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hC : 1 ≤ C := by linarith only [B.C_large]
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hE : 0 ≤ E := by
    dsimp only [E,paperQueryEnergyCoeff]
    exact mul_nonneg (sq_nonneg _) B.schedule.source.step_pos.le
  have hR : R^2*h/X.η = E/k := X.query_corrector_energy_exact B k₀
  have hpos : 0 < h := gridPhysicalStep_pos (X.N_pos B) (X.a_lt_b B) k₀.2
  have hp0 : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 2).trans
    (physMomentOrder_ge_two _ _ _ _ _ (by linarith only [B.C_large]) X.etaPos hpos
      (Real.exp_pos _) (X.query_ε_lt_quarter B))
  have harg : 0 < C*(1+E/k) := by positivity
  have hlog₀ : 0 ≤ Real.log (C*(1+E)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC (by linarith))
  have hlog : Real.log (C*(1+E/k)) ≤ Real.log (C*(1+E)) := by
    apply Real.log_le_log harg
    have hdiv : E/k ≤ E := div_le_self hE hk
    gcongr
  have hp : p ≤ A*k := by
    have heq : p = C*(1+Real.log (C*(1+E/k))+k) := by
      dsimp only [p]
      rw [physMomentOrder_literal _ _ _ _ _ X.etaPos.ne', hR]
      change C*(1+Real.log (C*(1+E/k)/Real.exp (-k))) = _
      rw [Real.log_div harg.ne' (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add, add_assoc]
    rw [heq]
    change C*(1+Real.log (C*(1+E/k))+k) ≤ C*(2+Real.log (C*(1+E)))*k
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC0.le
    nlinarith only [hlog,hk,mul_nonneg hlog₀ (sub_nonneg.mpr hk)]
  have hA : 0 ≤ A := by change 0 ≤ C*(2+Real.log (C*(1+E))); positivity
  have hquad : (E/k)*p^2 ≤ E*A^2*k := by
    have hp2 := pow_le_pow_left₀ hp0 hp 2
    calc
      _ ≤ (E/k)*(A*k)^2 := mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ = _ := by field_simp [hk0.ne']
  have hq : (X.q B:ℝ) ≤ 2*k := by
    unfold PaperPhysicalInput.q
    rw [one_mul]
    exact (Nat.ceil_lt_add_one hk0.le).le.trans (by linarith)
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hc₂ : 2+(C+1)*A+C*(C+1)*E*A^2 ≤ c := le_max_right _ _
  let NP := paperPredictorCells B.CJ B.Cr B.Cm X.η
  have hcells : (X.Jp B+1)*(X.m B)=NP := rfl
  rw [hcells,hR]
  calc
    _ ≤ (NP:ℝ)+2*k+((C+1)*(A*k)+C*(C+1)*(E*A^2*k)) := by
      have low : (C*(C+1))*((E/k)*p^2) ≤ (C*(C+1))*(E*A^2*k) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
      have up : (C*(C+1))*(E/k)*p^2 ≤ (C*(C+1))*(E*A^2*k) :=
        (mul_assoc _ _ _).le.trans low
      exact add_le_add (add_le_add le_rfl hq)
        (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) up)
    _ = (NP:ℝ)+(2+(C+1)*A+C*(C+1)*E*A^2)*k := by ring
    _ ≤ c*(k+(NP:ℝ)) := by
      calc
        _ ≤ c*(NP:ℝ)+c*k := add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) hc₁)
          (mul_le_mul_of_nonneg_right hc₂ hk0.le)
        _ = _ := by ring
    _ ≤ _ := Nat.le_ceil _

set_option maxHeartbeats 1500000 in
/-- Deterministic on every possible oracle reply sequence, not only almost
sure under the implemented randomness and not an expected count. -/
theorem paidCappedProgram_replies_bound
    (z : V) (bank : ℕ → Fin (X.q B) → V) (predictor : ℕ → X.PredictorTape B)
    (corrector : ℕ → ∀ k : Addr (X.N B) (X.J B), X.CorrectorSeed B k)
    {y : V} {trace : List (ScoreEvent (Fin d))}
    (h : Replies (X.paidCappedProgram B z bank predictor corrector) y trace) :
    (trace.length : ℝ) ≤ paperLiteralQueryConstant B * (X.L)^5 * cappedQueryShape X.ds X.η X.L := by
  let c := paperQueryLocalCoeff B
  let NB := paperLocalVisitBudget c (X.k B) (paperPredictorCells B.CJ B.Cr B.Cm X.η)
  have hbound : trace.length ≤ (X.M B)*NB :=
    concretePaidCapped_replies_le (X.a_lt_b B) (X.N_pos B) X.etaPos B.C_large
      (Real.exp_pos _) (X.query_ε_lt_quarter B) B.ca (X.hf B) X.η (X.σ B)
      (X.m B) (X.Jp B) (X.r B) (X.m_pos B) (X.r_fits B) (X.radius B) (X.M B)
      (startTag z) (fun y : V => Real.sqrt X.δ • y) bank predictor corrector NB
      (fun k _ => X.query_local_allowance B k) h
  have hC : 1 ≤ B.C := by linarith only [B.C_large]
  have hcount : 1 ≤ X.T*X.D/(4*X.σ B) := by
    have hh := paper_log_scales X.ambient X.intrinsicOne X.intrinsicAmbient X.etaPos X.etaLe X.deltaPos
      X.deltaLe X.xiPos X.xiLt.le hC B.schedule.source.step_pos B.schedule.localMargins.step_one
    have hT : (1/2:ℝ)*Real.log ((d:ℝ)/(X.δ*X.ξ^2)) = X.T := by dsimp only [T,paperQueryHorizon]; ring
    rw [hT] at hh
    exact hh.2.2.2.2.2.2.2
  have hσ : 0 < X.σ B := div_pos B.schedule.source.step_pos (by
    have := X.query_k_one B
    positivity)
  have hD : 1 ≤ X.D := by have := X.L_gt_two B; unfold D; linarith only [X.intrinsicOne,this]
  have geom := coarse_step_rounding (zero_lt_one.trans (X.T_gt_one B)) hD hσ X.etaPos X.etaLe hcount
  let hc := step (X.hf B) (X.J B)
  have hcoarse : paperCoarseStep X.T X.D (X.σ B) X.η = hc := by
    rw [paper_raw_cap_coarse_eq_step]
    unfold hc PaperPhysicalInput.hf
    rw [X.time_width]
    rfl
  have hround : (2*X.σ B)/max (X.η*X.D) (Real.sqrt X.D) ≤ hc := geom.2.1.le.trans_eq hcoarse
  have hdepth : (2:ℝ)^(X.J B) ≤ 2*Real.sqrt X.D :=
    geom.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hcap : X.M B = paperCappedVisitBudget B.schedule.capCoeff (X.k B) X.T hc X.ds (X.J B) := rfl
  rw [hcap] at hbound
  exact capped_query_scale_log5_of_paper_ceilings X.hAmbient (zero_le_one.trans X.intrinsicOne)
    X.intrinsicAmbient X.etaPos X.etaLe X.deltaPos X.deltaLe X.xiPos X.xiLt
    B.schedule.capCoeffPos.le (le_trans zero_le_one (le_max_left _ _)) hC B.schedule.source.step_pos
    B.J_pos.le B.r_pos.le B.m_pos.le hround hdepth hbound

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
