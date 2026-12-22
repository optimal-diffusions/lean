import DiffusionLower.Revision20261203.PreprocessingSineOrthantPrior

/-! Exact sampling of a bounded odd density tilt of a symmetric normal
using a single Gaussian and a single uniform random number. This keeps
the Gaussian label fixed and avoids a rejection tape that would expose
multiple labels during preprocessing. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

instance unitUniform_probability : IsProbabilityMeasure unitUniform := by
  constructor
  simp [unitUniform,Real.volume_Icc]

theorem unitUniform_le {a : ℝ} (_ha : 0≤a) (ha' : a≤1) :
    unitUniform (Iic a) = ENNReal.ofReal a := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Iic,
    show Iic a ∩ Icc 0 1 = Icc 0 a by ext x; simp only [mem_inter_iff,mem_Iic,mem_Icc]; constructor <;> grind,
    Real.volume_Icc,sub_zero]

theorem unitUniform_gt {a : ℝ} (ha : 0≤a) (_ha' : a≤1) :
    unitUniform (Ioi a)=ENNReal.ofReal (1-a) := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Ioi,
    show Ioi a ∩ Icc 0 1 = Ioc a 1 by ext x; simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]; constructor <;> grind,
    Real.volume_Ioc]

def singleNormalFlip (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2≤F p.1/2 then p.1 else -p.1

theorem singleNormalFlip_measurable {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (singleNormalFlip F) :=
  measurable_fst.ite (measurableSet_le measurable_snd ((hF.comp measurable_fst).div_const 2))
    measurable_fst.neg

theorem singleNormalFlip_law (F : ℝ → ℝ) (hF : Measurable F)
    (hLo : ∀ x, 0≤F x) (hHi : ∀ x, F x≤2) (hSym : ∀ x, F (-x)=2-F x) :
    ((gaussianReal 0 1).prod unitUniform).map (singleNormalFlip F)=
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (F x)) := by
  classical
  let G := gaussianReal 0 1
  let w := fun x => F x/2
  have hw (x : ℝ) : w x∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hLo x) (by norm_num), by unfold w; linarith only [hHi x]⟩
  ext E hE
  rw [Measure.map_apply (singleNormalFlip_measurable hF) hE,withDensity_apply _ hE,
    ← lintegral_indicator hE,Measure.prod_apply (hE.preimage (singleNormalFlip_measurable hF))]
  let a : ℝ → ℝ≥0∞ := E.indicator (fun x => ENNReal.ofReal (w x))
  let b : ℝ → ℝ≥0∞ := E.indicator (fun x => ENNReal.ofReal (1-w (-x)))
  have ha : Measurable a := ((hF.div_const 2).ennreal_ofReal).indicator hE
  have hb : Measurable b := ((measurable_const.sub
    ((hF.comp measurable_id.neg).div_const 2)).ennreal_ofReal).indicator hE
  have hCut (x : ℝ) : unitUniform (Prod.mk x ⁻¹' (singleNormalFlip F ⁻¹' E))=a x+b (-x) := by
    let s := if x∈E then Iic (w x) else ∅
    let t := if -x∈E then Ioi (w x) else ∅
    have hs : MeasurableSet s := by unfold s; split_ifs; exacts [measurableSet_Iic,MeasurableSet.empty]
    have ht : MeasurableSet t := by unfold t; split_ifs; exacts [measurableSet_Ioi,MeasurableSet.empty]
    have hd : Disjoint s t := by
      unfold s t
      split_ifs <;> simp [disjoint_left]
    have hset : Prod.mk x ⁻¹' (singleNormalFlip F ⁻¹' E)=s∪t := by
      ext u
      change (if u≤w x then x else -x)∈E ↔ u∈s∪t
      by_cases H : u≤w x <;> by_cases h : x∈E <;> by_cases h' : -x∈E <;>
        simp [s,t,H,h,h',lt_of_not_ge,not_lt.mpr]
    rw [hset,measure_union hd ht]
    have ht' : unitUniform t = b (-x) := by
      by_cases h : -x∈E <;> simp [t,b,h,unitUniform_gt (hw x).1 (hw x).2]
    have hs' : unitUniform s = a x := by
      by_cases h : x∈E <;> simp [s,a,h,unitUniform_le (hw x).1 (hw x).2]
    rw [hs',ht']
  simp_rw [hCut]
  change (∫⁻ x, a x+b (-x) ∂G)=_
  rw [lintegral_add_left ha]
  have hNeg : G.map (fun x => -x)=G := by
    unfold G
    rw [gaussianReal_map_neg,neg_zero]
  have hS : (∫⁻ x, b (-x) ∂G)=(∫⁻ x, b x ∂G) := by
    conv_rhs => rw [← hNeg]
    exact (lintegral_map hb measurable_id.neg).symm
  rw [hS,← lintegral_add_left ha]
  apply lintegral_congr
  intro x
  by_cases he : x∈E
  · simp only [a,b,indicator_of_mem he]
    have h0 : 0≤1-w (-x) := sub_nonneg.2 (hw (-x)).2
    rw [← ENNReal.ofReal_add (hw x).1 h0]
    congr 1
    unfold w
    rw [hSym]
    ring
  · simp [a,b,he]

end
end DiffusionLower.Revision20261203
