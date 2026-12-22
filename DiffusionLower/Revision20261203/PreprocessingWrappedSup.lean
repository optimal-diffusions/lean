import DiffusionLower.Revision20261203.PreprocessingWrappedPhaseLaw

/-! Uniform upper envelope of the wrapped Gaussian: an elementary
two-sided Riemann sum over disjoint intervals oriented toward the mode.
This avoids any unverified exchange of a Fourier series and derivatives. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

private def farLatticeCells (ℓ u : ℝ) (n : ℤ) : Set ℝ :=
  if 1 ≤ n then Ico (u+ℓ*((n:ℝ)-1)) (u+ℓ*(n:ℝ))
  else if n ≤ -2 then Ico (u+ℓ*(n:ℝ)) (u+ℓ*((n:ℝ)+1)) else ∅

private theorem farLatticeCells_measurable (ℓ u : ℝ) (n : ℤ) :
    MeasurableSet (farLatticeCells ℓ u n) := by
  unfold farLatticeCells
  split_ifs <;> simp

private theorem farLatticeCells_disjoint {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ) :
    Pairwise (fun i j => Disjoint (farLatticeCells ℓ u i) (farLatticeCells ℓ u j)) := by
  suffices h : ∀ i j : ℤ, i<j → Disjoint (farLatticeCells ℓ u i) (farLatticeCells ℓ u j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h i j hij
    · exact (h j i hij).symm
  intro i j hij
  unfold farLatticeCells
  split_ifs with pi ni pj nj pj' nj'
  all_goals try (simp only [disjoint_empty,empty_disjoint])
  all_goals
    apply disjoint_left.2
    intro x hi hj
    simp only [mem_Ico] at hi hj
    have hC : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1≤j by omega)
    have ht1 := mul_le_mul_of_nonneg_left hC hℓ.le
    have ht2 := mul_le_mul_of_nonneg_left
      (show (i:ℝ) ≤ (j:ℝ)-1 from by linarith) hℓ.le
    have huij (hp : 1 ≤ i) (hn : j ≤ -2) : False := by omega
    first
    | exact huij (by omega) (by omega)
    | nlinarith only [hi.1,hi.2,hj.1,hj.2,ht1,ht2,hℓ]
    | have hC' : (i:ℝ)+1 ≤ (j:ℝ)-1 := by
        exact_mod_cast (show i+1≤j-1 by omega)
      nlinarith only [hi.1,hi.2,hj.1,hj.2,mul_le_mul_of_nonneg_left hC' hℓ.le]

theorem periodic_weight_unimodal_sup {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu0 : 0 ≤ u) (hu1 : u ≤ ℓ)
    (f : ℝ → ℝ≥0∞) (_hf : Measurable f) (hA : AntitoneOn f (Ici 0))
    (hM : MonotoneOn f (Iic 0)) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) :
    periodicOneDimWeight ℓ f u ≤ (∫⁻ x, f x)+2*(ENNReal.ofReal ℓ * B) := by
  let A := farLatticeCells ℓ u
  let q := fun n : ℤ => ENNReal.ofReal ℓ*f (u+ℓ*n)
  let k := fun n : ℤ => if n=0 then ENNReal.ofReal ℓ*B else
    if n= -1 then ENNReal.ofReal ℓ*B else 0
  have hBound (n : ℤ) : q n ≤ (∫⁻ x in A n, f x)+k n := by
    by_cases hN : 1 ≤ n
    · have hn : (1:ℝ) ≤ n := by exact_mod_cast hN
      have hPos : 0 ≤ u+ℓ*((n:ℝ)-1) :=
        add_nonneg hu0 (mul_nonneg hℓ.le (sub_nonneg.2 hn))
      have hR : (volume : Measure ℝ) (A n)=ENNReal.ofReal ℓ := by
        unfold A
        rw [farLatticeCells,ite_eq_left hN,Real.volume_Ico]
        congr 1
        ring
      have H : (∫⁻ x in A n, f (u+ℓ*n)) ≤ ∫⁻ x in A n, f x := by
        apply lintegral_mono_ae
        apply (ae_restrict_iff' (farLatticeCells_measurable ℓ u n)).2
        refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [farLatticeCells,ite_eq_left hN] at hx
        exact hA (show 0 ≤ x from hPos.trans hx.1)
          (show 0 ≤ u+ℓ*(n:ℝ) from (hPos.trans hx.1).trans hx.2.le) hx.2.le
      rw [setLIntegral_const,hR,mul_comm] at H
      exact H.trans (le_self_add)
    · by_cases hP : n ≤ -2
      · have hn : (n:ℝ) ≤ -2 := by exact_mod_cast hP
        have hNeg : u+ℓ*((n:ℝ)+1) ≤ 0 := by
          have H := mul_le_mul_of_nonneg_left (show (n:ℝ)+1 ≤ -1 by linarith) hℓ.le
          linarith
        have hR : (volume : Measure ℝ) (A n)=ENNReal.ofReal ℓ := by
          unfold A
          rw [farLatticeCells,ite_eq_right hN,ite_eq_left hP,Real.volume_Ico]
          congr 1
          ring
        have H : (∫⁻ x in A n, f (u+ℓ*n)) ≤ ∫⁻ x in A n, f x := by
          apply lintegral_mono_ae
          apply (ae_restrict_iff' (farLatticeCells_measurable ℓ u n)).2
          refine Filter.Eventually.of_forall (fun x hx => ?_)
          rw [farLatticeCells,ite_eq_right hN,ite_eq_left hP] at hx
          exact hM (show u+ℓ*(n:ℝ) ≤ 0 from hx.1.trans (hx.2.le.trans hNeg))
            (show x ≤ 0 from hx.2.le.trans hNeg) hx.1
        rw [setLIntegral_const,hR,mul_comm] at H
        exact H.trans (le_self_add)
      · have hn : n=0 ∨ n= -1 := by omega
        have hk : k n=ENNReal.ofReal ℓ*B := by rcases hn with h|h <;> simp [k,h]
        rw [hk]
        exact (mul_le_mul' le_rfl (hB _)).trans le_add_self
  have hK : (∑' n, k n)=2*(ENNReal.ofReal ℓ*B) := by
    have hZ (n : ℤ) (hn : n ∉ ({0,-1} : Finset ℤ)) : k n=0 := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
      simp [k,hn.1,hn.2]
    rw [tsum_eq_sum (s:=({0,-1} : Finset ℤ)) hZ,Finset.sum_insert,Finset.sum_singleton]
    · simp [k,two_mul]
    · decide
  unfold periodicOneDimWeight
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum hBound).trans ?_
  rw [ENNReal.tsum_add,hK,← lintegral_iUnion (farLatticeCells_measurable ℓ u)
    (farLatticeCells_disjoint hℓ u)]
  exact add_le_add (setLIntegral_le_lintegral _ _) le_rfl


theorem periodicOneDimWeight_integer_shift (ℓ : ℝ) (f : ℝ → ℝ≥0∞) (u : ℝ) (k : ℤ) :
    periodicOneDimWeight ℓ f (u+ℓ*k)=periodicOneDimWeight ℓ f u := by
  unfold periodicOneDimWeight
  congr 1
  let e := Equiv.addRight k
  calc
    _ = ∑' n : ℤ, f (u+ℓ*(e n:ℤ)) := by
      apply tsum_congr
      intro n
      congr 1
      change u+ℓ*(k:ℝ)+ℓ*(n:ℝ)=u+ℓ*((n+k:ℤ):ℝ)
      push_cast
      ring
    _ = _ := e.tsum_eq (fun n : ℤ => f (u+ℓ*(n:ℝ)))

theorem wrapped_gaussian_uniform_envelope {ℓ : ℝ} (hℓ : 0 < ℓ)
    {s : ℝ≥0} (hs : 0 < s) (u : ℝ) :
    periodicOneDimWeight ℓ (gaussianPDF 0 s) u ≤
      1+2*(ENNReal.ofReal ℓ*ENNReal.ofReal ((Real.sqrt (2*Real.pi*(s:ℝ)))⁻¹)) := by
  let F := gaussianPDF 0 s
  let B := (Real.sqrt (2*Real.pi*(s:ℝ)))⁻¹
  have hB0 : 0 ≤ B := inv_nonneg.2 (Real.sqrt_nonneg _)
  have ht : 0 ≤ 2*(s:ℝ) := by positivity
  have hA : AntitoneOn F (Ici 0) := by
    intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    unfold F gaussianPDF gaussianPDFReal
    simp only [sub_zero]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hB0
    apply Real.exp_le_exp.2
    exact div_le_div_of_nonneg_right
      (neg_le_neg ((sq_le_sq₀ hx hy).2 hxy)) ht
  have hM : MonotoneOn F (Iic 0) := by
    intro x hx y hy hxy
    change x ≤ 0 at hx
    change y ≤ 0 at hy
    unfold F gaussianPDF gaussianPDFReal
    simp only [sub_zero]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hB0
    apply Real.exp_le_exp.2
    have hSq : y^2 ≤ x^2 := by
      simpa only [neg_sq] using ((sq_le_sq₀ (neg_nonneg.mpr hy) (neg_nonneg.mpr hx)).2 (neg_le_neg hxy))
    exact div_le_div_of_nonneg_right (neg_le_neg hSq) ht
  have hB (x : ℝ) : F x ≤ ENNReal.ofReal B := by
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal B
    simp only [sub_zero]
    exact mul_le_of_le_one_right hB0
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht))
  let j : ℤ := ⌊u/ℓ⌋
  let v := u-ℓ*j
  have hj0 := Int.floor_le (u/ℓ)
  have hj1 := Int.lt_floor_add_one (u/ℓ)
  have hv0 : 0 ≤ v := by
    have H := (le_div_iff₀ hℓ).1 hj0
    unfold v j
    nlinarith
  have hv1 : v ≤ ℓ := by
    have H := (div_lt_iff₀ hℓ).1 hj1
    unfold v j
    nlinarith
  have hu : v+ℓ*j=u := by unfold v; ring
  rw [← hu,periodicOneDimWeight_integer_shift]
  exact (periodic_weight_unimodal_sup hℓ hv0 hv1 F (measurable_gaussianPDF _ _) hA hM hB).trans_eq
    (by rw [lintegral_gaussianPDF_eq_one _ hs.ne'])
end
end DiffusionLower.Revision20261203
