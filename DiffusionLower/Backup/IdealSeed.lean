import DiffusionLower.Backup.IdealAuxiliary

/-! # Fixed primitive seeds for the literal parameterized ideal auxiliary laws
C2 of the reviewed actual clipping contract. These are actual pushforward
identities and measurable integrals, without an oracle or accuracy premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}
abbrev IdealRowSeed (d : ℕ) := ℝ × (Euc d × Euc d)

def idealPrimitiveSeedLaw (d : ℕ) : Measure (IdealRowSeed d) :=
  PoissonRejection.unitUniform.prod ((stdGaussian (Euc d)).prod (stdGaussian (Euc d)))

def idealRowSeedLaw (h : Euc d) (v : ℝ) : Measure (IdealRowSeed d) :=
  PoissonRejection.unitUniform.prod (idealAuxLaw h v)

def idealSeedMap (h : Euc d) (v : ℝ) (s : IdealRowSeed d) : IdealRowSeed d :=
  (s.1,(h+Real.sqrt (v/2) • s.2.1,Real.sqrt (v/2) • s.2.2))

instance (d : ℕ) : IsProbabilityMeasure (idealPrimitiveSeedLaw d) := by
  unfold idealPrimitiveSeedLaw
  infer_instance
instance (h : Euc d) (v : ℝ) : IsProbabilityMeasure (idealRowSeedLaw h v) := by
  unfold idealRowSeedLaw
  infer_instance

@[fun_prop] theorem measurable_idealSeedMap (v : ℝ) :
    Measurable (fun p : Euc d × IdealRowSeed d => idealSeedMap p.1 v p.2) := by
  unfold idealSeedMap
  fun_prop

theorem idealRowSeedLaw_eq_map (h : Euc d) (v : ℝ) :
    idealRowSeedLaw h v=(idealPrimitiveSeedLaw d).map (idealSeedMap h v) := by
  unfold idealRowSeedLaw idealPrimitiveSeedLaw idealAuxLaw arcGaussian
  simp only [zero_add]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have he := Measure.map_prod_map PoissonRejection.unitUniform
    ((stdGaussian (Euc d)).prod (stdGaussian (Euc d))) measurable_id
    (show Measurable (Prod.map (fun z : Euc d => h+Real.sqrt (v/2) • z)
      (fun z : Euc d => Real.sqrt (v/2) • z)) by fun_prop)
  have hmaps : Prod.map id (Prod.map (fun z : Euc d => h+Real.sqrt (v/2) • z)
      (fun z : Euc d => Real.sqrt (v/2) • z)) = idealSeedMap h v := by funext p; rfl
  rw [hmaps] at he
  simpa only [Measure.map_id] using he

variable {Y : Type*} [MeasurableSpace Y]

theorem measurable_integral_idealRowSeedLaw {center : Y → Euc d}
    (hc : Measurable center) (v : ℝ) {F : Y × IdealRowSeed d → ℝ} (hF : Measurable F) :
    Measurable (fun y => ∫ s, F (y,s) ∂idealRowSeedLaw (center y) v) := by
  have he : (fun y => ∫ s, F (y,s) ∂idealRowSeedLaw (center y) v) =
      fun y => ∫ s, F (y,idealSeedMap (center y) v s) ∂idealPrimitiveSeedLaw d := by
    funext y
    rw [idealRowSeedLaw_eq_map]
    have hm : Measurable (idealSeedMap (center y) v) :=
      (measurable_idealSeedMap v).comp (measurable_const.prodMk measurable_id)
    have hf : Measurable (fun s : IdealRowSeed d => F (y,s)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [he]
  have hm : Measurable (fun p : Y × IdealRowSeed d => (p.1,idealSeedMap (center p.1) v p.2)) :=
    measurable_fst.prodMk ((measurable_idealSeedMap v).comp ((hc.comp measurable_fst).prodMk measurable_snd))
  exact (hF.comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_lintegral_idealRowSeedLaw {center : Y → Euc d}
    (hc : Measurable center) (v : ℝ) {F : Y × IdealRowSeed d → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun y => ∫⁻ s, F (y,s) ∂idealRowSeedLaw (center y) v) := by
  have he : (fun y => ∫⁻ s, F (y,s) ∂idealRowSeedLaw (center y) v) =
      fun y => ∫⁻ s, F (y,idealSeedMap (center y) v s) ∂idealPrimitiveSeedLaw d := by
    funext y
    rw [idealRowSeedLaw_eq_map]
    have hm : Measurable (idealSeedMap (center y) v) :=
      (measurable_idealSeedMap v).comp (measurable_const.prodMk measurable_id)
    have hf : Measurable (fun s : IdealRowSeed d => F (y,s)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact lintegral_map hf hm
  rw [he]
  have hm : Measurable (fun p : Y × IdealRowSeed d => (p.1,idealSeedMap (center p.1) v p.2)) :=
    measurable_fst.prodMk ((measurable_idealSeedMap v).comp ((hc.comp measurable_fst).prodMk measurable_snd))
  exact (hF.comp hm).lintegral_prod_right'

theorem measurable_integral_arcGaussian {center : Y → Euc d}
    (hc : Measurable center) (v : ℝ) {F : Y × Euc d → ℝ} (hF : Measurable F) :
    Measurable (fun y => ∫ x, F (y,x) ∂arcGaussian (center y) v) := by
  have he : (fun y => ∫ x, F (y,x) ∂arcGaussian (center y) v) =
      fun y => ∫ z, F (y,center y+Real.sqrt v • z) ∂stdGaussian (Euc d) := by
    funext y
    rw [arcGaussian]
    have hm : Measurable (fun z : Euc d => center y+Real.sqrt v • z) := by fun_prop
    have hf : Measurable (fun x : Euc d => F (y,x)) := hF.comp (measurable_const.prodMk measurable_id)
    exact integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [he]
  exact (hF.comp (measurable_fst.prodMk ((hc.comp measurable_fst).add
    (measurable_const_smul _ |>.comp measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_lintegral_arcGaussian {center : Y → Euc d}
    (hc : Measurable center) (v : ℝ) {F : Y × Euc d → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun y => ∫⁻ x, F (y,x) ∂arcGaussian (center y) v) := by
  have he : (fun y => ∫⁻ x, F (y,x) ∂arcGaussian (center y) v) =
      fun y => ∫⁻ z, F (y,center y+Real.sqrt v • z) ∂stdGaussian (Euc d) := by
    funext y
    rw [arcGaussian]
    have hm : Measurable (fun z : Euc d => center y+Real.sqrt v • z) := by fun_prop
    have hf : Measurable (fun x : Euc d => F (y,x)) := hF.comp (measurable_const.prodMk measurable_id)
    exact lintegral_map hf hm
  rw [he]
  exact (hF.comp (measurable_fst.prodMk ((hc.comp measurable_fst).add
    (measurable_const_smul _ |>.comp measurable_snd)))).lintegral_prod_right'

end DiffusionLower.Backup
