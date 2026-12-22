import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual two-sided Hoeffding for the product of bounded log weights,
and for a finite simultaneous phase/variance mesh. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem iid_bounded_hoeffding_right {f : X → ℝ} (hf : Measurable f)
    {a b : ℝ} (hb : ∀ x, f x ∈ Icc a b) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {p | r ≤ ∑ i, (f (p i) - ∫ x, f x ∂μ)} ≤
        exp (-r^2/(2*(n:ℝ)*((‖b-a‖₊/2)^2:ℝ≥0))) := by
  let F := fun i : Fin n => fun p : Fin n → X => f (p i)-∫ x, f x ∂μ
  let c : ℝ≥0 := (‖b-a‖₊/2)^2
  have hconst : AEMeasurable (fun x => f x-∫ y, f y ∂μ) μ := (hf.sub_const _).aemeasurable
  have hIndep : iIndepFun F (Measure.pi (fun _ : Fin n => μ)) :=
    iIndepFun_pi (fun _ => hconst)
  have hComp (i : Fin n) : Measurable (fun p : Fin n → X => f (p i)) :=
    hf.comp (measurable_pi_apply i)
  have hSub (i : Fin n) : HasSubgaussianMGF (F i) c (Measure.pi (fun _ : Fin n => μ)) := by
    have H := hasSubgaussianMGF_of_mem_Icc (μ:=Measure.pi (fun _ : Fin n => μ)) (hComp i).aemeasurable
      (Filter.Eventually.of_forall (fun p => hb (p i)))
    have hInt : (∫ p : Fin n → X, f (p i) ∂Measure.pi (fun _ => μ)) = ∫ x, f x ∂μ :=
      integral_comp_eval hf.aestronglyMeasurable
    rw [hInt] at H
    exact H
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
    (s:=Finset.univ) (c:=fun _ => c) (fun i _ => hSub i) hr
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,
    NNReal.coe_natCast] at H
  simpa only [F,c,mul_assoc] using H

theorem iid_bounded_hoeffding_two_sided {f : X → ℝ} (hf : Measurable f)
    {a b : ℝ} (hb : ∀ x, f x ∈ Icc a b) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {p | r ≤ |∑ i, (f (p i) - ∫ x, f x ∂μ)|} ≤
        2*exp (-r^2/(2*(n:ℝ)*((‖b-a‖₊/2)^2:ℝ≥0))) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let F := fun p : Fin n → X => ∑ i, (f (p i)-∫ x, f x ∂μ)
  let E := fun a : Bool => if a then {p : Fin n → X | r ≤ F p} else {p | r ≤ -F p}
  have hF : {p : Fin n → X | r ≤ |F p|}=E true ∪ E false := by
    ext p
    simp [E,le_abs]
  have hPos : ν.real (E true) ≤ exp (-r^2/(2*(n:ℝ)*((‖b-a‖₊/2)^2:ℝ≥0))) :=
    iid_bounded_hoeffding_right μ hf hb n hr
  have hNeg : ν.real (E false) ≤ exp (-r^2/(2*(n:ℝ)*((‖b-a‖₊/2)^2:ℝ≥0))) := by
    have H := iid_bounded_hoeffding_right μ (f:=fun x => -f x) hf.neg
      (a:=-b) (b:=-a) (fun x => ⟨neg_le_neg (hb x).2,neg_le_neg (hb x).1⟩) n hr
    have hW : -a - -b=b-a := by ring
    have hS (p : Fin n → X) :
        (∑ i, (-f (p i) - ∫ x, -f x ∂μ)) = -F p := by
      unfold F
      rw [integral_neg,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    simpa only [E,Bool.false_eq_true,ite_false,hS,hW] using H
  change ν.real {p | r ≤ |F p|} ≤ _
  rw [hF]
  exact (measureReal_union_le _ _).trans ((add_le_add hPos hNeg).trans_eq (by ring))

end
end DiffusionLower.Revision20261203
