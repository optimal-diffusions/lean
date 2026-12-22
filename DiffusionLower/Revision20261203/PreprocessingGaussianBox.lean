import DiffusionLower.Revision20261203.PreprocessingGaussianSplit
import Mathlib.MeasureTheory.Measure.Continuity

/-! The legal truncated Gaussian prior costs only half the exponent of
the exponential adaptive reconstruction bound. Condition only after
obtaining the unconditioned bound. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

def gaussianCoordinateBox {m : ℕ} (B : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i, |u i| ≤ B}

theorem gaussianCoordinateBox_measurable {m : ℕ} (B : ℝ) :
    MeasurableSet (gaussianCoordinateBox (m:=m) B) := by
  have h : gaussianCoordinateBox (m:=m) B =
      ⋂ i : Fin m, {u : EuclideanSpace ℝ (Fin m) | |u i| ≤ B} := by ext; simp [gaussianCoordinateBox]
  rw [h]
  exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)

private theorem exists_gaussian_interval_large :
    ∃ B : ℝ, 0 < B ∧ ENNReal.ofReal (exp (-(1:ℝ)/32)) ≤ gaussianReal 0 1 (Icc (-B) B) := by
  let A := fun n : ℕ => Icc (-(n:ℝ)) (n:ℝ)
  have hA : Monotone A := by
    intro a b hab
    have h : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact Icc_subset_Icc (neg_le_neg h) h
  have hU : ⋃ n, A n = (univ : Set ℝ) := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨n,hn⟩ := exists_nat_gt |u|
    exact mem_iUnion.2 ⟨n,abs_le.mp hn.le⟩
  have hOne : (⨆ n, gaussianReal 0 1 (A n))=1 := by
    rw [← hA.measure_iUnion,hU,measure_univ]
  have hLt : ENNReal.ofReal (exp (-(1:ℝ)/32)) < ⨆ n, gaussianReal 0 1 (A n) := by
    rw [hOne,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hLt
  refine ⟨(n:ℝ)+1,by positivity,hn.le.trans (measure_mono ?_)⟩
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem exists_gaussian_box_half_exponent :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, ENNReal.ofReal (exp (-(m:ℝ)/32)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))) (gaussianCoordinateBox B) := by
  obtain ⟨B,hB,hProb⟩ := exists_gaussian_interval_large
  refine ⟨B,hB,?_⟩
  intro m
  rw [← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop) (gaussianCoordinateBox_measurable B)]
  have hBox : (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹'
      gaussianCoordinateBox B = univ.pi (fun _ : Fin m => Icc (-B) B) := by
    ext u
    simp [gaussianCoordinateBox,abs_le,Pi.le_def,forall_and]
  rw [hBox,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have H := pow_le_pow_left' hProb m
  rw [← ENNReal.ofReal_pow (exp_nonneg _),← exp_nat_mul] at H
  rwa [show (m:ℝ)*(-(1:ℝ)/32)=-(m:ℝ)/32 by ring] at H

/-- Exact conditional normalization with an explicit exponential ledger. -/
theorem box_conditioning_preserves_exponential_small_ball {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {F E : Set X} (hE : MeasurableSet E) {m : ℕ}
    (hF : ENNReal.ofReal (exp (-(m:ℝ)/32)) ≤ ν F)
    (hProb : ν E ≤ ENNReal.ofReal (exp (-(m:ℝ)/16))) :
    ((ν F)⁻¹ • ν.restrict F) E ≤ ENNReal.ofReal (exp (-(m:ℝ)/32)) := by
  rw [Measure.smul_apply,Measure.restrict_apply hE,smul_eq_mul]
  calc
    _ ≤ (ENNReal.ofReal (exp (-(m:ℝ)/32)))⁻¹*ENNReal.ofReal (exp (-(m:ℝ)/16)) :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hF) ((measure_mono inter_subset_left).trans hProb)
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos (exp_pos _),← ENNReal.ofReal_mul (by positivity),
        ← exp_neg,← exp_add]
      congr 2
      ring

end
end DiffusionLower.Revision20261203
