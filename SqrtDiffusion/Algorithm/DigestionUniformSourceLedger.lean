import SqrtDiffusion.Algorithm.DigestionFixedBankScoreBudget

/-! Sum every genuine fixed-selector and retained-predictor charge as an
unnormalized source mass. The only multiplier on the weighted score terms
is dyadic length, not the number of sites or the ambient dimension. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

abbrev WeightedSite (N : ℕ) := Site N → ℝ≥0∞
abbrev WeightedCandidate (N J : ℕ) := Site N → Level J → ℝ≥0∞

def globalNativeNumerical (N J : ℕ) (selector retained predictor : ℝ) : ℝ :=
  (N:ℝ)*(selector+((J:ℝ)+1)*(retained+predictor))

def globalNativeScore (J : ℕ) (T selector predictor : ℝ) : ℝ :=
  ((J:ℝ)+1)*T*(selector+predictor)

local instance nativeUniformLedgerAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

set_option maxHeartbeats 700000 in
theorem native_source_ledger_sum_raw {N J : ℕ} {hf T : ℝ}
    (hh : 0 ≤ hf) (hTime : (N:ℝ)*hf = T)
    (src : WeightedSite N) (retain pred : WeightedCandidate N J)
    (sNum rNum pNum sCoeff pCoeff err : ℝ≥0∞)
    (hSrc : ∀ s : Site N, s.val < N →
      src s ≤ sNum +
        ENNReal.ofReal (availableWeight J hf s)*(sCoeff*err))
    (hRet : ∀ (s : Site N) (j : Level J), Allowed N J s.val j.val → retain s j ≤ rNum)
    (hPred : ∀ (s : Site N) (j : Level J), Allowed N J s.val j.val →
      pred s j ≤ pNum +
        ENNReal.ofReal (step hf j.val)*(pCoeff*err)) :
    (∑ s : Site N, if s.val < N then src s +
      ∑ j : Level J, if Allowed N J s.val j.val then retain s j+pred s j else 0 else 0) ≤
      (N:ℝ≥0∞)*(sNum+((J+1:ℕ):ℝ≥0∞)*(rNum+pNum)) +
      ENNReal.ofReal (((J:ℝ)+1)*T)*((sCoeff+pCoeff)*err) := by
  classical
  have hmajor :
      (∑ s : Site N, if s.val < N then src s +
        ∑ j : Level J, if Allowed N J s.val j.val then retain s j+pred s j else 0 else 0)
      ≤ ∑ s : Site N, if s.val < N then src s +
        ∑ j : Level J, if Allowed N J s.val j.val then
          (rNum+pNum)+
            ENNReal.ofReal (step hf j.val)*(pCoeff*err) else 0 else 0 := by
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : s.val < N
    · simp only [ite_eq_left hs]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : Allowed N J s.val j.val
      · simpa only [ite_eq_left hj, ← add_assoc] using add_le_add (hRet s j hj) (hPred s j hj)
      · simp only [ite_eq_right hj,le_refl]
    · simp only [ite_eq_right hs,le_refl]
  rw [← hTime]
  exact hmajor.trans (paper_sum_live_candidate_ledger hh _ _ _ _ err hSrc)

theorem native_selector_only_sum_raw {N J : ℕ} {hf T : ℝ}
    (hh : 0 ≤ hf) (hTime : (N:ℝ)*hf = T)
    (src : WeightedSite N) (sNum sCoeff err : ℝ≥0∞)
    (hSrc : ∀ s : Site N, s.val < N →
      src s ≤ sNum+ENNReal.ofReal (availableWeight J hf s)*(sCoeff*err)) :
    (∑ s : Site N, if s.val < N then src s else 0) ≤
      (N:ℝ≥0∞)*sNum+ENNReal.ofReal (((J:ℝ)+1)*T)*(sCoeff*err) := by
  classical
  simpa only [zero_mul,mul_zero,add_zero,Finset.sum_const_zero,ite_self,hTime] using
    paper_sum_live_candidate_ledger hh sNum 0 sCoeff 0 err hSrc

theorem native_weighted_score_ofReal (J : ℕ) {T S P error : ℝ}
    (ht : 0 ≤ T) (hs : 0 ≤ S) (hp : 0 ≤ P) :
    ENNReal.ofReal (((J:ℝ)+1)*T)*((ENNReal.ofReal S+ENNReal.ofReal P)*ENNReal.ofReal error) =
      ENNReal.ofReal (globalNativeScore J T S P*error) := by
  rw [← ENNReal.ofReal_add hs hp, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

end SqrtDiffusion.Algorithm.Digestion
