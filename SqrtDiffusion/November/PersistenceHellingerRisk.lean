import SqrtDiffusion.November.PersistencePhysicalComparison

open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Hist" => WindowHistory E
local notation "G" n => windowHistoryReference ι n

private theorem stopped_ratio_good (v : (j : ℕ) → Hist j → E) (n : ℕ) (x : Hist n)
    (good : persistenceAccum v n x≤1) :
    persistenceHistoryRatio v n x=persistenceHistoryRatio (persistenceStoppedShift v) n x := by
  induction n with
  | zero => rfl
  | succ j ih =>
    change persistenceAccum v j x.1+‖v j x.1‖^2≤1 at good
    have g := ih x.1 (by linarith only [good,sq_nonneg (‖v j x.1‖)])
    dsimp only [persistenceHistoryRatio]
    rw [g,persistenceStoppedShift,ite_eq_left good]

private theorem ratio_pull (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ)
    (f : Hist n → ℝ) (mf : Measurable f) :
    (∫ x,f (persistenceRecenter v n x) ∂G n)=∫ x,persistenceHistoryRatio v n x*f x ∂G n := by
  have den := (persistenceRecenter_law v mv n).trans (persistenceHistory_density v mv n)
  have m := measurable_persistenceRecenter v mv n
  rw [←integral_map m.aemeasurable mf.aestronglyMeasurable,den,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ENNReal.ofReal (persistenceHistoryRatio v n x)) from ENNReal.measurable_ofReal.comp (measurable_persistenceHistoryRatio v mv n))
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae;filter_upwards with x
  rw [ENNReal.toReal_ofReal (persistenceHistoryRatio_pos v n x).le];rfl

private theorem tri_int (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Integrable (fun x => persistenceTri (persistenceHistoryRatio v n x)) (G n) := by
  have m := measurable_persistenceHistoryRatio v mv n
  apply ((integrable_const (1:ℝ)).add (persistenceHistoryRatio_integrable v mv n)).mono'
    ((show Measurable (fun x => persistenceTri (persistenceHistoryRatio v n x)) by unfold persistenceTri;fun_prop).aestronglyMeasurable)
  filter_upwards with x
  have b := persistenceTri_bounds (persistenceHistoryRatio_pos v n x).le
  rw [Real.norm_of_nonneg ((sq_nonneg _).trans b.1)];exact b.2

/-- After the first budget crossing, the bounded part of triangular
discrimination is charged by the scalar inequality 1+s ≤ (4/3)T(s)+8/3. The linear density terms cancel. -/
theorem persistence_full_tri_cap (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    (∫ x,persistenceTri (persistenceHistoryRatio v n x) ∂G n)≤4*(∫ x,persistenceBudget v n x ∂G n) := by
  let u := persistenceStoppedShift v
  let r := persistenceHistoryRatio v n
  let s := persistenceHistoryRatio u n
  let B := persistenceBudget v n
  have mu := measurable_persistenceStoppedShift v mv
  have ir := persistenceHistoryRatio_integrable v mv n
  have is' := persistenceHistoryRatio_integrable u mu n
  have it := tri_int u mu n
  have iB := persistence_budget_integrable v mv n
  have mass (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) :
      (∫ x,persistenceHistoryRatio v n x ∂G n)=1 := by
    simpa using (ratio_pull v mv n (fun _ => 1) measurable_const).symm
  have dif : Integrable (fun x => r x-s x) (G n) := ir.sub is'
  have add : Integrable (fun x => (4/3:ℝ)*persistenceTri (s x)+(r x-s x)) (G n) := (it.const_mul _).add (ir.sub is')
  have est : (∫ x,persistenceTri (r x) ∂G n)≤∫ x,((4/3:ℝ)*persistenceTri (s x)+(r x-s x))+(8/3:ℝ)*B x ∂G n := by
    apply integral_mono (tri_int v mv n) (add.add (iB.const_mul (8/3:ℝ)))
    intro x
    change persistenceTri (r x)≤(4/3:ℝ)*persistenceTri (s x)+(r x-s x)+(8/3:ℝ)*B x
    by_cases low : persistenceAccum v n x≤1
    · have e : r x=s x := stopped_ratio_good v n x low
      have nn : 0≤B x := le_min zero_le_one (persistenceAccum_nonneg v n x)
      rw [e];linarith only [nn,(sq_nonneg _).trans (persistenceTri_bounds (persistenceHistoryRatio_pos u n x).le).1]
    · have cap : B x=1 := min_eq_left (le_of_not_ge low)
      have rn : 0<r x := persistenceHistoryRatio_pos v n x
      have sn : 0<s x := persistenceHistoryRatio_pos u n x
      have lo : (3*(1+s x)-8)/4≤persistenceTri (s x) := by
        unfold persistenceTri;apply (le_div_iff₀ (by linarith)).mpr;nlinarith only [sq_nonneg (s x-3)]
      rw [cap];linarith only [(persistenceTri_bounds rn.le).2,lo]
  have tr := persistence_stopped_tri v mv n
  change (∫ x,persistenceTri (s x) ∂G n)≤∫ x,B x ∂G n at tr
  rw [integral_add add (iB.const_mul (8/3:ℝ)),integral_add (it.const_mul (4/3:ℝ)) dif,integral_const_mul,integral_const_mul,
    integral_sub ir is'] at est
  have m1 : (∫ x,r x ∂G n)=1 := mass v mv
  have m2 : (∫ x,s x ∂G n)=1 := mass u mu
  rw [m1,m2] at est
  change (∫ x,persistenceTri (r x) ∂G n)≤4*(∫ x,B x ∂G n)
  linarith

private theorem square_risk (r h : ℝ) (hr : 0≤r) :
    2-4*(r*(1-h)^2+h^2)≤persistenceTri r+1-r := by
  have a : 0<1+r := by positivity
  unfold persistenceTri
  suffices h' : (2-4*(r*(1-h)^2+h^2)-1+r)*(1+r)≤(r-1)^2 by linarith only [(le_div_iff₀ a).mpr h']
  nlinarith only [sq_nonneg ((1+r)*h-r)]

theorem persistence_capped_risk (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ)
    (h : Hist n → ℝ) (mh : Measurable h) (unit : ∀ x,h x∈Icc 0 1) :
    2-4*((∫ x,(1-h (persistenceRecenter v n x))^2 ∂G n)+(∫ x,h x^2 ∂G n))≤4*(∫ x,persistenceBudget v n x ∂G n) := by
  let r := persistenceHistoryRatio v n
  let f := fun x => (1-h x)^2
  let g := fun x => h x^2
  have mf : Measurable f := (measurable_const.sub mh).pow_const _
  have mg : Measurable g := mh.pow_const _
  have mr := measurable_persistenceHistoryRatio v mv n
  have ir := persistenceHistoryRatio_integrable v mv n
  have ig := persistence_unit_integrable (G n) g mg (fun x => ⟨sq_nonneg _,by dsimp [g];nlinarith only [mul_nonneg (unit x).1 (sub_nonneg.mpr (unit x).2),(unit x).2]⟩)
  have rf : Integrable (fun x => r x*f x) (G n) := by
    apply ir.mono' ((mr.mul mf).aestronglyMeasurable)
    filter_upwards with x
    change ‖r x*f x‖≤r x
    have nn : 0≤r x := (persistenceHistoryRatio_pos v n x).le
    rw [norm_mul,Real.norm_of_nonneg nn,Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_right nn
    nlinarith only [mul_nonneg (unit x).1 (sub_nonneg.mpr (unit x).2),(unit x).1]
  have body : Integrable (fun x => r x*f x+g x) (G n) := rf.add ig
  have it := tri_int v mv n
  have rt : Integrable (fun x => persistenceTri (r x)+1) (G n) := it.add (integrable_const _)
  have e := integral_mono ((integrable_const (2:ℝ)).sub (body.const_mul 4)) (rt.sub ir) (fun x => square_risk (r x) (h x) (persistenceHistoryRatio_pos v n x).le)
  change (∫ x,2-4*(r x*f x+g x) ∂G n)≤∫ x,persistenceTri (r x)+1-r x ∂G n at e
  have mass : (∫ x,r x ∂G n)=1 := by simpa [r] using (ratio_pull v mv n (fun _ => 1) measurable_const).symm
  rw [integral_sub (integrable_const _) (body.const_mul 4),integral_const_mul,integral_add rf ig,
    integral_sub rt ir,integral_add it (integrable_const _)] at e
  change 2-4*((∫ x,f (persistenceRecenter v n x) ∂G n)+(∫ x,g x ∂G n))≤_
  rw [ratio_pull _ mv _ f mf]
  have tr := persistence_full_tri_cap v mv n
  change (∫ x,persistenceTri (r x) ∂G n)≤_ at tr
  have c1 : (∫ _ : Hist n,(1:ℝ) ∂G n)=1 := by simp
  have c2 : (∫ _ : Hist n,(2:ℝ) ∂G n)=2 := by simp
  rw [c1,c2] at e
  change 2-4*((∫ x,r x*f x ∂G n)+(∫ x,g x ∂G n))≤(∫ x,persistenceTri (r x) ∂G n)+1-(∫ x,r x ∂G n) at e
  change 2-4*((∫ x,r x*f x ∂G n)+(∫ x,g x ∂G n))≤_
  linarith

end SqrtDiffusion.November
