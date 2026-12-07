import DiffusionLower.Backup.BoundedTilt

/-!
# Forward-KL obstruction from actual disjoint rare recognition cells

This is a direct bounded-test proof of the entropy-radius step in (5.7):
use the same union in the negative part of every test, rather than paying
a logarithmic loss for ignoring the total rare mass.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Ambiguity.Revised

variable {X : Type*} [MeasurableSpace X]

/-- A shared output Q has a cell with no more than its uniform share of 
the entire union, including the case when Q never visits that union. -/
theorem exists_small_cell {n : ℕ} (hn : 0 < n) (Q : Measure X) [IsProbabilityMeasure Q]
    (Γ : Fin n → Set X) (hΓ : ∀ j, MeasurableSet (Γ j))
    (hdisj : Pairwise (fun i j => Disjoint (Γ i) (Γ j))) :
    ∃ j, Q.real (Γ j) ≤ Q.real (⋃ i, Γ i)/(n:ℝ) := by
  classical
  have hsum : Q.real (⋃ i, Γ i) = ∑ j, Q.real (Γ j) :=
    measureReal_iUnion_fintype hdisj hΓ
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcard : (∑ _j : Fin n, Q.real (⋃ i, Γ i)/(n:ℝ)) = Q.real (⋃ i, Γ i) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hle : (∑ j : Fin n, Q.real (Γ j)) ≤ ∑ _j : Fin n, Q.real (⋃ i, Γ i)/(n:ℝ) := by
    rw [hcard,hsum]
  obtain ⟨j,_hj,h⟩ := Finset.exists_le_of_sum_le hU hle
  exact ⟨j,h⟩

set_option maxHeartbeats 700000 in
/-- Actual arbitrary-output minimax bound in the forward (target||output) KL
orientation. It needs only the true disjoint cells and their own union mass. -/
theorem rare_cell_minimax {n : ℕ} (hn : 0 < n)
    (P : Fin n → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (Q : Measure X) [IsProbabilityMeasure Q] (Γ : Fin n → Set X)
    (hΓ : ∀ j, MeasurableSet (Γ j)) (hdisj : Pairwise (fun i j => Disjoint (Γ i) (Γ j))) {β : ℝ}
    (hHit : ∀ j, β/2 ≤ (P j).real (Γ j))
    (hTotal : ∀ j, (P j).real (⋃ i, Γ i) ≤ 2*β) :
    ∃ j, ENNReal.ofReal (β/2*Real.log n-2*β*Real.log 2) ≤ klDiv (P j) Q := by
  classical
  obtain ⟨j,hj⟩ := exists_small_cell hn Q Γ hΓ hdisj
  refine ⟨j,?_⟩
  by_cases hfin : klDiv (P j) Q = ∞
  · simp [hfin]
  let U := ⋃ i, Γ i
  have hU : MeasurableSet U := MeasurableSet.iUnion hΓ
  have hsubset : Γ j ⊆ U := Set.subset_iUnion Γ j
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
  have hlog₂ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  let I := (Γ j).indicator (fun _ : X => (1:ℝ))
  let J := U.indicator (fun _ : X => (1:ℝ))
  let f := fun x => Real.log (n:ℝ)*I x-Real.log 2*J x
  have hI : Measurable I := measurable_const.indicator (hΓ j)
  have hJ : Measurable J := measurable_const.indicator hU
  have hf : Measurable f := (hI.const_mul _).sub (hJ.const_mul _)
  have hBound (x : X) : |f x| ≤ Real.log (n:ℝ) + Real.log 2 := by
    by_cases hx : x ∈ Γ j
    · have hu := hsubset hx
      simp only [f,I,J,Set.indicator_of_mem hx,Set.indicator_of_mem hu,mul_one]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlog,abs_of_nonneg hlog₂])
    · by_cases hu : x ∈ U
      · simp only [f,I,J,Set.indicator_of_notMem hx,Set.indicator_of_mem hu,mul_zero,mul_one,
          zero_sub,abs_neg,abs_of_nonneg hlog₂]
        linarith
      · simp [f,I,J,hx,hu,add_nonneg hlog hlog₂]
  have hM (R : Measure X) [IsProbabilityMeasure R] :
      (∫ x, f x ∂R) = Real.log (n:ℝ)*R.real (Γ j)-Real.log 2*R.real U := by
    dsimp [f]
    rw [integral_sub (((integrable_const (1:ℝ)).indicator (hΓ j)).const_mul _)
      (((integrable_const (1:ℝ)).indicator hU).const_mul _),
      integral_const_mul,integral_const_mul]
    simp only [integral_indicator_const (1:ℝ) (hΓ j),integral_indicator_const (1:ℝ) hU,
      smul_eq_mul,mul_one]
  have hex (x : X) : Real.exp (f x) = (1:ℝ)+(n-1)/2*I x-(1/2:ℝ)*J x := by
    by_cases hx : x ∈ Γ j
    · have hu := hsubset hx
      simp only [f,I,J,Set.indicator_of_mem hx,Set.indicator_of_mem hu,mul_one]
      rw [Real.exp_sub, Real.exp_log hnR, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      ring
    · by_cases hu : x ∈ U
      · simp only [f,I,J,Set.indicator_of_notMem hx,Set.indicator_of_mem hu,mul_zero,mul_one,
          zero_sub,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),add_zero]
        norm_num
      · simp [f,I,J,hx,hu]
  have hZ : (∫ x, Real.exp (f x) ∂Q) ≤ 1 := by
    simp_rw [hex]
    have hi : Integrable I Q := (integrable_const _).indicator (hΓ j)
    have hk : Integrable J Q := (integrable_const _).indicator hU
    have hConst : Integrable (fun _ : X => (1:ℝ)) Q := integrable_const 1
    have hAdd : Integrable (fun x => (1:ℝ)+(n-1)/2*I x) Q :=
      hConst.add (hi.const_mul _)
    rw [integral_sub hAdd (hk.const_mul _),
      integral_add hConst (hi.const_mul _),
      integral_const_mul,integral_const_mul]
    have hiQ : (∫ x, I x ∂Q) = Q.real (Γ j) := by
      change (∫ x, (Γ j).indicator (fun _ : X => (1:ℝ)) x ∂Q) = _
      rw [integral_indicator_const _ (hΓ j), smul_eq_mul, mul_one]
    have hkQ : (∫ x, J x ∂Q) = Q.real U := by
      change (∫ x, U.indicator (fun _ : X => (1:ℝ)) x ∂Q) = _
      rw [integral_indicator_const _ hU, smul_eq_mul, mul_one]
    simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,hiQ,hkQ]
    have hj' : (n:ℝ)*Q.real (Γ j) ≤ Q.real U := by
      rw [mul_comm]
      exact (le_div_iff₀ hnR).mp hj
    nlinarith [measureReal_nonneg (μ:=Q) (s:=Γ j)]
  have hlogZ : Real.log (∫ x, Real.exp (f x) ∂Q) ≤ 0 := by
    exact Real.log_nonpos (integral_nonneg (fun x => (Real.exp_pos (f x)).le)) hZ
  have hA := Backup.bounded_tilt_kl_identity (P j) Q hf hBound hfin
  have hx := ENNReal.toReal_nonneg (a := klDiv (P j) (Q.tilted f))
  rw [hA.2,hM] at hx
  have h1 := mul_le_mul_of_nonneg_left (hHit j) hlog
  have h2 := mul_le_mul_of_nonneg_left (hTotal j) hlog₂
  have hb : β/2*Real.log n-2*β*Real.log 2 ≤ (klDiv (P j) Q).toReal := by linarith
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ENNReal.ofReal_toReal hfin)

end DiffusionLower.Ambiguity.Revised
