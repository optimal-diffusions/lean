import SqrtDiffusion.Algorithm.Execution.CorrectorReturn

/-! # One physical score instruction per admissible drift request

Guide arithmetic and clipping are pure. Even a repeated or cache-coincident
request issues its own call. The zero-call off-domain branch is only a total
extension; it does not establish admissibility of any future simulator request.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)

def correctorDriftQuery (sigma : ℝ) (x : E) : Oracle.ScoreEvaluation (ι := ι) :=
  ⟨correctorQueryTime s eta sigma, correctorQueryPoint hJ s h eta z m stored sigma x⟩

def correctorDriftReply (sigma : ℝ) (y : E) : E :=
  Real.exp (-eta * correctorInverseClock eta sigma) • correctorClip R
    ((1 + eta) • (y - correctorGuidingMean hJ s h eta z m stored (correctorQueryTime s eta sigma)))

def correctorDriftCore (sigma : ℝ) (x : E) : ScoreProgram ι E :=
  (normalizedAsk (correctorDriftQuery hJ s h eta z m stored sigma x)).map
    (correctorDriftReply hJ s h eta R z m stored sigma)

def correctorDriftProgram (sigma : ℝ) (x : E) : ScoreProgram ι E :=
  if sigma ∈ Icc 0 (correctorClock eta h) then
    correctorDriftCore hJ s h eta R z m stored sigma x else .done 0

theorem correctorDriftCore_exactCalls (sigma : ℝ) (x : E) :
    ExactCalls 1 (correctorDriftCore hJ s h eta R z m stored sigma x) :=
  (normalizedAsk_exactCalls _).map _

theorem correctorDriftProgram_exactCalls (sigma : ℝ) (x : E) :
    ExactCalls (if sigma ∈ Icc 0 (correctorClock eta h) then 1 else 0)
      (correctorDriftProgram hJ s h eta R z m stored sigma x) := by
  by_cases hs : sigma ∈ Icc 0 (correctorClock eta h)
  · simpa only [correctorDriftProgram, ite_eq_left hs] using
      correctorDriftCore_exactCalls hJ s h eta R z m stored sigma x
  · simpa only [correctorDriftProgram, ite_eq_right hs] using ExactCalls.done (0 : E)

theorem run_correctorDriftCore (score : ℝ → E → E) (sigma : ℝ) (x : E) :
    run score (correctorDriftCore hJ s h eta R z m stored sigma x) =
      let q := correctorDriftQuery hJ s h eta z m stored sigma x
      (correctorDriftReply hJ s h eta R z m stored sigma (q.evaluate score),
        [(q, score q.variance q.physicalPoint)]) := rfl

/-- Literal arbitrary physical answer and exact one-event trace. -/
theorem replies_correctorDriftCore_iff (sigma : ℝ) (x value : E) (trace : List (ScoreEvent ι)) :
    Replies (correctorDriftCore hJ s h eta R z m stored sigma x) value trace ↔
      ∃ raw : E, let q := correctorDriftQuery hJ s h eta z m stored sigma x
        value = correctorDriftReply hJ s h eta R z m stored sigma (q.point + Oracle.noiseScale q.time • raw) ∧
        trace = [(q, raw)] := by
  constructor
  · intro hr
    cases hr with
    | call q next raw rest =>
      cases rest
      exact ⟨raw, rfl, rfl⟩
  · rintro ⟨raw, rfl, rfl⟩
    exact .call _ _ raw (.done _)

theorem run_correctorDriftProgram (score : ℝ → E → E) (sigma : ℝ) (x : E) :
    run score (correctorDriftProgram hJ s h eta R z m stored sigma x) =
      if sigma ∈ Icc 0 (correctorClock eta h) then
        let q := correctorDriftQuery hJ s h eta z m stored sigma x
        (correctorDriftReply hJ s h eta R z m stored sigma (q.evaluate score),
          [(q, score q.variance q.physicalPoint)]) else (0, []) := by
  by_cases hs : sigma ∈ Icc 0 (correctorClock eta h) <;>
    simp only [correctorDriftProgram, hs, ↓reduceIte, run_correctorDriftCore, run]

theorem norm_correctorDriftReply_le (hR : 0 ≤ R) (sigma : ℝ) (y : E) :
    ‖correctorDriftReply hJ s h eta R z m stored sigma y‖ ≤
      Real.exp (-eta * correctorInverseClock eta sigma) * R := by
  rw [correctorDriftReply, norm_smul_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_correctorClip_le hR _) (Real.exp_pos _).le

theorem correctorScale_mul_radius_le (heta : 0 < eta) (hR : 0 ≤ R) {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    Real.exp (-eta * correctorInverseClock eta sigma) * R ≤ R := by
  have ht := correctorInverseClock_nonneg heta hsigma
  have he : Real.exp (-eta * correctorInverseClock eta sigma) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right he hR

theorem correctorDriftCore_replies_norm (heta : 0 < eta) (hR : 0 ≤ R) {sigma : ℝ}
    (hsigma : 0 ≤ sigma) (x : E) {value : E} {trace : List (ScoreEvent ι)}
    (hr : Replies (correctorDriftCore hJ s h eta R z m stored sigma x) value trace) :
    ‖value‖ ≤ Real.exp (-eta * correctorInverseClock eta sigma) * R ∧
      Real.exp (-eta * correctorInverseClock eta sigma) * R ≤ R := by
  obtain ⟨raw, hv, _⟩ := (replies_correctorDriftCore_iff hJ s h eta R z m stored sigma x value trace).mp hr
  rw [hv]
  exact ⟨norm_correctorDriftReply_le hJ s h eta R z m stored hR sigma _,
    correctorScale_mul_radius_le eta R heta hR hsigma⟩

theorem correctorDriftProgram_replies_norm (heta : 0 < eta) (hR : 0 ≤ R) (sigma : ℝ) (x : E)
    {value : E} {trace : List (ScoreEvent ι)}
    (hr : Replies (correctorDriftProgram hJ s h eta R z m stored sigma x) value trace) : ‖value‖ ≤ R := by
  by_cases hs : sigma ∈ Icc 0 (correctorClock eta h)
  · rw [correctorDriftProgram, ite_eq_left hs] at hr
    exact le_trans (correctorDriftCore_replies_norm hJ s h eta R z m stored heta hR hs.1 x hr).1
      (correctorDriftCore_replies_norm hJ s h eta R z m stored heta hR hs.1 x hr).2
  · rw [correctorDriftProgram, ite_eq_right hs] at hr
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    simpa only [norm_zero] using hR

end SqrtDiffusion.Algorithm.Execution
