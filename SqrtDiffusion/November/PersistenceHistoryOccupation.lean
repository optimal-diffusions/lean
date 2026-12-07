import SqrtDiffusion.November.PersistenceOccupationChain

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Probability
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Hist" => WindowHistory E
local notation "G" n => windowHistoryReference ι n

def persistenceHistoryRatio (v : (j : ℕ) → Hist j → E) : (n : ℕ) → Hist n → ℝ
  | 0,_ => 1
  | j+1,w => persistenceHistoryRatio v j w.1*persistenceCellRatio (v j w.1) w.2

theorem persistenceHistoryRatio_pos (v : (j : ℕ) → Hist j → E) (n : ℕ) (w : Hist n) :
    0<persistenceHistoryRatio v n w := by
  induction n with
  | zero => exact zero_lt_one
  | succ j ih => exact mul_pos (ih w.1) (exp_pos _)

theorem measurable_persistenceHistoryRatio (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Measurable (persistenceHistoryRatio v n) := by
  induction n with
  | zero => exact measurable_const
  | succ j ih =>
    change Measurable (fun w : Hist j × E => persistenceHistoryRatio v j w.1*persistenceCellRatio (v j w.1) w.2)
    unfold persistenceCellRatio;fun_prop

theorem persistenceHistory_density (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    windowHistoryShifted v n=(G n).withDensity (fun w => ENNReal.ofReal (persistenceHistoryRatio v n w)) := by
  induction n with
  | zero => simp [persistenceHistoryRatio,windowHistoryReference,windowHistoryShifted]
  | succ j ih =>
    let r := persistenceHistoryRatio v j
    have mr := measurable_persistenceHistoryRatio v mv j
    let σ := fun w : Hist j × E => (w.1,w.2+v j w.1)
    have ms : Measurable σ := by dsimp [σ];fun_prop
    apply Measure.ext_of_lintegral _ _
    intro φ mφ
    change Hist j × E → ℝ≥0∞ at φ
    change Measurable (α:=Hist j × E) φ at mφ
    change (∫⁻ x,φ x ∂((windowHistoryShifted v j).prod (stdGaussian E)).map σ)=_
    change _=∫⁻ a : Hist j × E,φ a ∂((G j).prod (stdGaussian E)).withDensity (fun a => ENNReal.ofReal (r a.1*persistenceCellRatio (v j a.1) a.2))
    rw [lintegral_map mφ ms,lintegral_prod (fun a => φ (σ a)) (mφ.comp ms).aemeasurable,ih,
      lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun w => ENNReal.ofReal (persistenceHistoryRatio v j w)) from ENNReal.measurable_ofReal.comp mr)
        (show Measurable (fun x => ∫⁻ y,φ (σ (x,y)) ∂stdGaussian E) from (mφ.comp ms).lintegral_prod_right')]
    have mden : Measurable (fun a : Hist j × E => ENNReal.ofReal (r a.1*persistenceCellRatio (v j a.1) a.2)) := ENNReal.measurable_ofReal.comp (measurable_persistenceHistoryRatio v mv (j+1))
    change _=∫⁻ a : Hist j × E,φ a ∂((G j).prod (stdGaussian E)).withDensity (fun a => ENNReal.ofReal (r a.1*persistenceCellRatio (v j a.1) a.2))
    rw [lintegral_withDensity_eq_lintegral_mul _ mden mφ]
    change _=∫⁻ a : Hist j × E,ENNReal.ofReal (r a.1*persistenceCellRatio (v j a.1) a.2)*φ a ∂(G j).prod (stdGaussian E)
    rw [lintegral_prod _ (by unfold persistenceCellRatio;dsimp only [r];fun_prop)]
    apply lintegral_congr
    intro x
    have step := window_shiftedGaussian_test (v j x) (fun z => φ (x,z)) (mφ.comp (measurable_const.prodMk measurable_id))
    change ENNReal.ofReal (r x)*(∫⁻ z,φ (x,z+v j x) ∂stdGaussian E)=_
    rw [step,←lintegral_const_mul _ (by unfold windowExp;fun_prop)]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (persistenceHistoryRatio_pos v j x).le,mul_assoc]
    rfl

theorem persistenceHistoryRatio_integrable (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Integrable (persistenceHistoryRatio v n) (G n) := by
  let := windowHistoryShifted_prob v mv n
  have mass := congrArg (fun m : Measure (Hist n) => m univ) (persistenceHistory_density v mv n)
  simp only [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at mass
  refine ⟨(measurable_persistenceHistoryRatio v mv n).aestronglyMeasurable,?_⟩
  change (∫⁻ w,‖persistenceHistoryRatio v n w‖ₑ ∂G n)<⊤
  have en (w) : ‖persistenceHistoryRatio v n w‖ₑ=ENNReal.ofReal (persistenceHistoryRatio v n w) := by
    rw [←ofReal_norm,Real.norm_of_nonneg (persistenceHistoryRatio_pos v n w).le]
  simp_rw [en];rw [←mass];exact ENNReal.one_lt_top

private theorem triInt (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Integrable (fun x => persistenceTri (persistenceHistoryRatio v n x)) (G n) := by
  have m := measurable_persistenceHistoryRatio v mv n
  apply ((integrable_const (1:ℝ)).add (persistenceHistoryRatio_integrable v mv n)).mono'
    ((show Measurable (fun x => persistenceTri (persistenceHistoryRatio v n x)) by unfold persistenceTri;fun_prop).aestronglyMeasurable)
  filter_upwards with x
  have b := persistenceTri_bounds (persistenceHistoryRatio_pos v n x).le
  rw [Real.norm_of_nonneg ((sq_nonneg _).trans b.1)]
  exact b.2

def persistenceCellCost (v : E) := 2*(1-exp (-‖v‖^2/8))

theorem persistenceHistory_tri_chain (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    (∫ x,persistenceTri (persistenceHistoryRatio v n x) ∂G n)≤
      4*∑ j∈Finset.range n,∫ x,persistenceCellCost (v j x) ∂G j := by
  induction n with
  | zero => simp [persistenceHistoryRatio,persistenceTri]
  | succ j ih =>
    have ip := triInt v mv (j+1)
    let f := fun w : Hist j × E => persistenceTri (persistenceHistoryRatio v j w.1*persistenceCellRatio (v j w.1) w.2)
    change Integrable f ((G j).prod (stdGaussian E)) at ip
    have ic : Integrable (fun x => persistenceCellCost (v j x)) (G j) := by
      apply (integrable_const (2:ℝ)).mono' ((show Measurable (fun x => persistenceCellCost (v j x)) by unfold persistenceCellCost;fun_prop).aestronglyMeasurable)
      filter_upwards with x
      have a : exp (-‖v j x‖^2/8)≤1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg (‖v j x‖)])
      rw [Real.norm_of_nonneg (show 0≤persistenceCellCost (v j x) from mul_nonneg (by norm_num) (sub_nonneg.mpr a))]
      dsimp [persistenceCellCost];linarith [exp_pos (-‖v j x‖^2/8)]
    have step := integral_mono ip.integral_prod_left ((triInt v mv j).add (ic.const_mul 4))
      (fun x => persistenceTri_gaussian_step (persistenceHistoryRatio_pos v j x).le (v j x))
    change (∫ w,f w ∂(G j).prod (stdGaussian E))≤_
    rw [integral_prod f ip,Finset.sum_range_succ,mul_add]
    apply step.trans
    change (∫ x,persistenceTri (persistenceHistoryRatio v j x)+4*persistenceCellCost (v j x) ∂G j)≤_
    rw [integral_add (triInt v mv j) (ic.const_mul 4),integral_const_mul]
    exact add_le_add ih le_rfl

/-- Full finite-history H² charged only to the unshifted comparison history. -/
theorem persistenceHistory_hellinger_chain (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    letI := windowHistoryShifted_prob v mv n
    squaredHellinger (windowHistoryShifted v n) (G n)≤
      4*∑ j∈Finset.range n,∫ x,persistenceCellCost (v j x) ∂G j := by
  let := windowHistoryShifted_prob v mv n
  let Q := G n
  let P := windowHistoryShifted v n
  let r := persistenceHistoryRatio v n
  have mr := measurable_persistenceHistoryRatio v mv n
  have den := persistenceHistory_density v mv n
  have ac : P ≪ Q := by dsimp [P,Q];rw [den];exact withDensity_absolutelyContinuous _ _
  have d : P.rnDeriv Q=ᵐ[Q] fun x => ENNReal.ofReal (r x) := by
    dsimp [P,Q];rw [den];exact Measure.rnDeriv_withDensity _ (ENNReal.measurable_ofReal.comp mr)
  rw [squaredHellinger_eq_integral P Q Q ac Measure.AbsolutelyContinuous.rfl]
  apply le_trans (integral_mono_ae (integrable_sq_sub_sqrtDensity _ _ _) (triInt v mv n) ?_) (persistenceHistory_tri_chain v mv n)
  filter_upwards [d,Measure.rnDeriv_self Q] with x dx sx
  change (sqrt ((P.rnDeriv Q x).toReal)-sqrt ((Q.rnDeriv Q x).toReal))^2≤persistenceTri (r x)
  simp only [dx,sx,ENNReal.toReal_one,sqrt_one,ENNReal.toReal_ofReal (show 0≤r x from (persistenceHistoryRatio_pos v n x).le)]
  exact (persistenceTri_bounds (persistenceHistoryRatio_pos v n x).le).1

end SqrtDiffusion.November
