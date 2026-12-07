import SqrtDiffusion.Algorithm.NovemberGridSelectorLearnedQuery

/-! All adaptive covariance probe calls stay on the physical time horizon
by capacity admissibility. The predictor's interior mesh is not used. -/

noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

open SqrtDiffusion.Algorithm.UniformDyadicSelector SinglePath

theorem probeDuration_le_capacity (H σa : ℝ) (hH : 0 ≤ H)
    (hσ : 0 ≤ σa) (hσ' : σa ≤ 2) :
    0 ≤ Real.log (Oracle.queryScale (σa * H)) ∧
      Real.log (Oracle.queryScale (σa * H)) ≤ H := by
  have ha : 0 ≤ σa * H := mul_nonneg hσ hH
  have hp : 0 < 1 + σa * H := by linarith
  have hlo : 0 ≤ Real.log (1 + σa * H) := Real.log_nonneg (by linarith)
  have hup := Real.log_le_sub_one_of_pos hp
  have hmul := mul_le_mul_of_nonneg_right hσ' hH
  rw [Oracle.queryScale, Real.log_sqrt hp.le]
  constructor <;> linarith

theorem probeClock_mem {N J : ℕ} {i : Site N}
    (hi : i.val < N) {a b σa : ℝ} (hab : a ≤ b) (hσ : 0 ≤ σa) (hσ' : σa ≤ 2) :
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J i.val hi)
    let s := uniformClock a b i
    s ≤ s + Real.log (Oracle.queryScale (σa * H)) ∧
      s + Real.log (Oracle.queryScale (σa * H)) ≤ b := by
  dsimp only
  let hf := (b-a)/(N:ℝ)
  let H := step hf (capacity J i.val hi)
  let s := uniformClock a b i
  have hN : 0 < N := Nat.zero_lt_of_lt hi
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hhf : 0 ≤ hf := div_nonneg (sub_nonneg.mpr hab) hNR.le
  have hH : 0 ≤ H := by unfold H step; positivity
  have hD := probeDuration_le_capacity H σa hH hσ hσ'
  have hj : ((i.val : ℝ) + cells (capacity J i.val hi)) ≤ N := by
    exact_mod_cast (capacity_mem (J := J) hi).2.2
  have hsH : s + H ≤ b := by
    change a + (i.val : ℝ) * hf + (cells (capacity J i.val hi) : ℝ) * hf ≤ b
    have h := mul_le_mul_of_nonneg_right hj hhf
    have he : (N:ℝ)*hf = b-a := by dsimp [hf]; field_simp
    rw [add_mul, he] at h
    linarith
  change s ≤ s + Real.log (Oracle.queryScale (σa * H)) ∧ s + Real.log (Oracle.queryScale (σa * H)) ≤ b
  exact ⟨le_add_of_nonneg_right hD.1, by linarith [hD.2]⟩

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
