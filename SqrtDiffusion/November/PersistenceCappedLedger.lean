import SqrtDiffusion.November.PersistenceEulerBrownian

open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Hist" => WindowHistory E
local notation "G" n => windowHistoryReference ι n

def persistenceAccum (v : (j : ℕ) → Hist j → E) : (n : ℕ) → Hist n → ℝ
  | 0,_ => 0
  | j+1,w => persistenceAccum v j w.1+‖v j w.1‖^2

def persistenceBudget (v : (j : ℕ) → Hist j → E) (j : ℕ) (x : Hist j) :=
  min 1 (persistenceAccum v j x)

def persistenceStoppedShift (v : (j : ℕ) → Hist j → E) (j : ℕ) (x : Hist j) :=
  if persistenceAccum v j x+‖v j x‖^2≤1 then v j x else 0

theorem persistenceAccum_nonneg (v : (j : ℕ) → Hist j → E) (n : ℕ) (x : Hist n) :
    0≤persistenceAccum v n x := by
  induction n with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg (ih x.1) (sq_nonneg _)

theorem measurable_persistenceAccum (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Measurable (persistenceAccum v n) := by
  induction n with
  | zero => exact measurable_const
  | succ j ih => exact (ih.comp measurable_fst).add (((mv j).comp measurable_fst).norm.pow_const 2)

theorem measurable_persistenceStoppedShift (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Measurable (persistenceStoppedShift v n) := by
  exact Measurable.ite (measurableSet_le ((measurable_persistenceAccum v mv n).add ((mv n).norm.pow_const 2)) measurable_const)
    (mv n) measurable_const

theorem persistence_budget_integrable (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Integrable (persistenceBudget v n) (G n) := by
  apply (integrable_const (1:ℝ)).mono' ((measurable_const.min (measurable_persistenceAccum v mv n)).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_min zero_le_one (persistenceAccum_nonneg v n x))]
  exact min_le_left _ _

theorem persistence_stopped_agreement (v : (j : ℕ) → Hist j → E) (n : ℕ) (w : Hist n)
    (low : persistenceAccum v n (persistenceRecenter (persistenceStoppedShift v) n w)≤1) :
    persistenceRecenter v n w=persistenceRecenter (persistenceStoppedShift v) n w := by
  induction n with
  | zero => rfl
  | succ j ih =>
    let x := persistenceRecenter (persistenceStoppedShift v) j w.1
    change persistenceAccum v j x+‖v j x‖^2≤1 at low
    have h := ih w.1 (show persistenceAccum v j x≤1 by linarith only [low,sq_nonneg (‖v j x‖)])
    change (persistenceRecenter v j w.1,w.2+v j (persistenceRecenter v j w.1))=(x,w.2+persistenceStoppedShift v j x)
    rw [h];change (x,w.2+v j x)=(x,w.2+persistenceStoppedShift v j x)
    rw [persistenceStoppedShift,ite_eq_left low]

private theorem cell_paid (v : (j : ℕ) → Hist j → E) (j : ℕ) (x : Hist j) :
    4*persistenceCellCost (persistenceStoppedShift v j x)≤
      persistenceBudget v (j+1) (x,(0:E))-persistenceBudget v j x := by
  let e := persistenceAccum v j x
  let a := ‖v j x‖^2
  change 4*persistenceCellCost (if e+a≤1 then v j x else 0)≤min 1 (e+a)-min 1 e
  by_cases low : e+a≤1
  · have a0 : 0≤a := sq_nonneg _
    rw [ite_eq_left low,min_eq_right low,min_eq_right (by linarith : e≤1)]
    dsimp [persistenceCellCost,a]
    linarith only [add_one_le_exp (-‖v j x‖^2/8)]
  · rw [ite_eq_right low,min_eq_left (le_of_not_ge low)]
    simp [persistenceCellCost]

theorem persistence_stopped_tri (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    (∫ x,persistenceTri (persistenceHistoryRatio (persistenceStoppedShift v) n x) ∂G n)≤
      ∫ x,persistenceBudget v n x ∂G n := by
  let u := persistenceStoppedShift v
  have mu := measurable_persistenceStoppedShift v mv
  apply (persistenceHistory_tri_chain u mu n).trans
  induction n with
  | zero => simp [persistenceBudget,persistenceAccum]
  | succ j ih =>
    let D := fun x : Hist j => persistenceBudget v (j+1) (x,(0:E))
    let B := persistenceBudget v j
    let c := fun x : Hist j => persistenceCellCost (u j x)
    have eq : (∫ x,persistenceBudget v (j+1) x ∂G (j+1))=∫ x,D x ∂G j := by
      change (∫ w : Hist j × E,D w.1 ∂(G j).prod (stdGaussian E))=_
      simp [integral_fun_fst]
    have mD : Measurable D := measurable_const.min ((measurable_persistenceAccum v mv j).add ((mv j).norm.pow_const 2))
    have iD : Integrable D (G j) := by
      apply (integrable_const (1:ℝ)).mono' mD.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0≤D x from le_min zero_le_one (persistenceAccum_nonneg v (j+1) (x,(0:E))))]
      exact min_le_left _ _
    have ic : Integrable c (G j) := by
      apply (integrable_const (2:ℝ)).mono' ((show Measurable c by dsimp [c,persistenceCellCost];fun_prop).aestronglyMeasurable)
      filter_upwards with x
      have a : exp (-‖u j x‖^2/8)≤1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg (‖u j x‖)])
      rw [Real.norm_of_nonneg (show 0≤c x from mul_nonneg (by norm_num) (sub_nonneg.mpr a))]
      dsimp [c,persistenceCellCost];linarith [exp_pos (-‖u j x‖^2/8)]
    have iB := persistence_budget_integrable v mv j
    have pay := integral_mono (ic.const_mul 4) (iD.sub iB) (cell_paid v j)
    change (∫ x,(4:ℝ)*c x ∂G j)≤∫ x,D x-B x ∂G j at pay
    rw [integral_const_mul,integral_sub iD iB] at pay
    rw [eq,Finset.sum_range_succ,mul_add]
    change _+4*(∫ x,c x ∂G j)≤_
    linarith

/-- A finite-history bounded loss is transferred at a cost of four times
the comparison expectation of capped normalized energy. -/
theorem persistence_capped_loss (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ)
    (φ : Hist n → ℝ) (mφ : Measurable φ) (unit : ∀ x,φ x∈Icc 0 1) :
    (∫ w,φ (persistenceRecenter v n w) ∂G n)≤2*(∫ w,φ w ∂G n)+4*(∫ w,persistenceBudget v n w ∂G n) := by
  let u := persistenceStoppedShift v
  let D := persistenceBudget v n
  let F := fun w : Hist n => if persistenceAccum v n w≤1 then φ w else 1
  let r := persistenceHistoryRatio u n
  let μ := G n
  have mu := measurable_persistenceStoppedShift v mv
  have mF : Measurable F := Measurable.ite (measurableSet_le (measurable_persistenceAccum v mv n) measurable_const) mφ measurable_const
  have cap x : F x∈Icc 0 1 := by dsimp [F];split <;> simp_all
  have bounded {k : Hist n → ℝ} (mk : Measurable k) (b : ∀ x,k x∈Icc 0 1) : Integrable k μ := by
    apply (integrable_const (1:ℝ)).mono' mk.aestronglyMeasurable
    filter_upwards with x;rw [Real.norm_of_nonneg (b x).1];exact (b x).2
  have m := measurable_persistenceRecenter u mu n
  have m' := measurable_persistenceRecenter v mv n
  have first : (∫ w,φ (persistenceRecenter v n w) ∂μ)≤∫ w,F (persistenceRecenter u n w) ∂μ := by
    apply integral_mono (bounded (mφ.comp m') (fun _ => unit _)) (bounded (mF.comp m) (fun _ => cap _))
    intro w
    change φ (persistenceRecenter v n w)≤F (persistenceRecenter u n w)
    by_cases h : persistenceAccum v n (persistenceRecenter u n w)≤1
    · rw [persistence_stopped_agreement v n w h];exact le_of_eq (ite_eq_left h).symm
    · exact (unit _).2.trans_eq (ite_eq_right h).symm
  have den := (persistenceRecenter_law u mu n).trans (persistenceHistory_density u mu n)
  have mr := measurable_persistenceHistoryRatio u mu n
  have tr := persistence_stopped_tri v mv n
  have iD := persistence_budget_integrable v mv n
  have comp : (∫ w,F (persistenceRecenter u n w) ∂μ)=(∫ w,r w*F w ∂μ) := by
    rw [←integral_map m.aemeasurable mF.aestronglyMeasurable]
    change (∫ w,F w ∂(G n).map (persistenceRecenter u n))=_
    rw [den,integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => ENNReal.ofReal (persistenceHistoryRatio u n x)) from ENNReal.measurable_ofReal.comp mr)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))];apply integral_congr_ae
    filter_upwards with x;rw [ENNReal.toReal_ofReal (persistenceHistoryRatio_pos u n x).le];rfl
  have ir := persistenceHistoryRatio_integrable u mu n
  have irF : Integrable (fun w => r w*F w) μ := by
    apply ir.mono' ((mr.mul mF).aestronglyMeasurable)
    filter_upwards with w;change ‖persistenceHistoryRatio u n w*F w‖≤_;rw [norm_mul,Real.norm_of_nonneg (persistenceHistoryRatio_pos u n w).le,Real.norm_of_nonneg (cap w).1]
    exact mul_le_of_le_one_right (persistenceHistoryRatio_pos u n w).le (cap w).2
  let trf := fun w : Hist n => persistenceTri (r w)
  have it : Integrable trf μ := by
    apply ((integrable_const (1:ℝ)).add ir).mono' ((show Measurable trf by dsimp [trf,r,persistenceTri];fun_prop).aestronglyMeasurable)
    filter_upwards with x
    have b := persistenceTri_bounds (persistenceHistoryRatio_pos u n x).le
    rw [Real.norm_of_nonneg ((sq_nonneg _).trans b.1)];exact b.2
  have base : Integrable (fun w => φ w+D w) μ := (bounded mφ unit).add iD
  have est : (∫ w,r w*F w ∂μ)≤∫ w,2*(φ w+D w)+2*trf w ∂μ := by
    apply integral_mono irF ((base.const_mul 2).add (it.const_mul 2))
    intro w
    have nn : 0≤r w := (persistenceHistoryRatio_pos u n w).le
    have p := (persistenceTri_bounds nn).1
    have hF : F w≤φ w+D w := by
      dsimp only [F,D,persistenceBudget]
      split
      · exact le_add_of_nonneg_right (le_min zero_le_one (persistenceAccum_nonneg v n w))
      · rename_i h;rw [min_eq_left (le_of_not_ge h)];linarith [(unit w).1]
    have bound : r w≤2+2*(sqrt (r w)-1)^2 := by nlinarith [sq_sqrt nn,sq_nonneg (sqrt (r w)-2)]
    change _≤2*(φ w+D w)+2*persistenceTri (r w)
    nlinarith only [mul_le_mul_of_nonneg_right bound (cap w).1,
      mul_le_mul_of_nonneg_left (cap w).2 (sq_nonneg (sqrt (r w)-1)),hF,p]
  rw [comp] at first
  rw [integral_add (base.const_mul 2) (it.const_mul 2),integral_const_mul,integral_const_mul,
    integral_add (bounded mφ unit) iD] at est
  change (∫ w,trf w ∂μ)≤∫ w,D w ∂μ at tr
  change _≤2*(∫ w,φ w ∂μ)+4*(∫ w,D w ∂μ)
  linarith

end SqrtDiffusion.November
