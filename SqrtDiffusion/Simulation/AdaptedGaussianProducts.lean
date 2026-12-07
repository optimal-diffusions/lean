import SqrtDiffusion.Simulation.AdaptedGaussianMoments

/-! Finite strict-prefix Gaussian products and backward integration. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- Every coefficient sees exactly the coordinates before its own Gaussian factor. -/
def adaptedGaussianProduct (n : ℕ)
    (a : (j : Fin n) → α × (Fin j.val → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (z : α × (Fin n → EuclideanSpace ℝ ι)) : ℝ :=
  ∏ j : Fin n, ⟪a j (z.1, fun k => z.2 ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩), z.2 j⟫ /
    Real.sqrt 2

lemma measurable_adaptedGaussianProduct (n : ℕ)
    (a : (j : Fin n) → α × (Fin j.val → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (ha : ∀ j, Measurable (a j)) : Measurable (adaptedGaussianProduct n a) := by
  apply Finset.measurable_prod
  intro j _
  apply Measurable.div_const
  apply Measurable.inner
  · apply (ha j).comp
    exact measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply (⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ : Fin n)).comp measurable_snd)
  · exact (measurable_pi_apply j).comp measurable_snd

lemma gaussianProduct_last_preserving (μ : Measure α) [SFinite μ] (n : ℕ) :
    MeasurePreserving (fun z : α × (Fin (n+1) → EuclideanSpace ℝ ι) =>
      ((z.1, fun j : Fin n => z.2 j.castSucc), z.2 (Fin.last n)))
      (μ.prod (Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ ι)))
      ((μ.prod (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))).prod
        (stdGaussian (EuclideanSpace ℝ ι))) := by
  have he := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ ι)) (Fin.last n)
  have hs := Measure.measurePreserving_swap
    (μ := stdGaussian (EuclideanSpace ℝ ι))
    (ν := Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))
  have hp := (MeasurePreserving.id μ).prod (hs.comp he)
  have hq := (measurePreserving_prodAssoc μ
    (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))
    (stdGaussian (EuclideanSpace ℝ ι))).symm
  convert hq.comp hp using 1
  simp [MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_last, Fin.snocEquiv, Function.comp_def,
      MeasurableEquiv.prodAssoc, Equiv.prodAssoc, Prod.map]
  rfl

omit [MeasurableSpace α] in
lemma adaptedGaussianProduct_succ (n : ℕ)
    (a : (j : Fin (n+1)) → α × (Fin j.val → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (z : α × (Fin (n+1) → EuclideanSpace ℝ ι)) :
    adaptedGaussianProduct (n+1) a z =
      adaptedGaussianProduct n (fun j => a j.castSucc) (z.1, fun j => z.2 j.castSucc) *
        (⟪a (Fin.last n) (z.1, fun j : Fin n => z.2 j.castSucc), z.2 (Fin.last n)⟫ /
          Real.sqrt 2) := by
  unfold adaptedGaussianProduct
  rw [Fin.prod_univ_castSucc]
  rfl

theorem adaptedGaussianProduct_memLp_bound {μ : Measure α} [IsProbabilityMeasure μ]
    (n : ℕ) (p β : ℝ) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (a : (j : Fin n) → α × (Fin j.val → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, ‖a j z‖ ≤ β) :
    MemLp (adaptedGaussianProduct n a) (ENNReal.ofReal p)
      (μ.prod (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))) ∧
    eLpNorm (adaptedGaussianProduct n a) (ENNReal.ofReal p)
      (μ.prod (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal ((β * Real.sqrt (p-1) / Real.sqrt 2)^n) := by
  induction n with
  | zero =>
    have he : adaptedGaussianProduct 0 a = fun _ => (1 : ℝ) := by
      funext z
      simp [adaptedGaussianProduct]
    rw [he]
    have hp0 : ENNReal.ofReal p ≠ 0 := by exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    refine ⟨memLp_const 1, ?_⟩
    simp [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
  | succ n ih =>
    have hi := ih (fun j => a j.castSucc) (fun j => ha j.castSucc)
      (fun j => hab j.castSucc)
    have hs := adaptedGaussianStep_memLp_bound p β
      ((β * Real.sqrt (p-1) / Real.sqrt 2)^n) hp hβ (by positivity)
      (adaptedGaussianProduct n (fun j => a j.castSucc)) (a (Fin.last n))
      (measurable_adaptedGaussianProduct n _ (fun j => ha j.castSucc))
      (ha (Fin.last n)) (hab (Fin.last n)) hi.2
    have hm := gaussianProduct_last_preserving (ι := ι) μ n
    have hmeas : Measurable (fun z : (α × (Fin n → EuclideanSpace ℝ ι)) ×
        EuclideanSpace ℝ ι =>
        adaptedGaussianProduct n (fun j => a j.castSucc) z.1 *
          (⟪a (Fin.last n) z.1, z.2⟫ / Real.sqrt 2)) :=
      ((measurable_adaptedGaussianProduct n _ (fun j => ha j.castSucc)).comp measurable_fst).mul
        (((ha (Fin.last n)).comp measurable_fst).inner measurable_snd |>.div_const _)
    have he := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
      hmeas.aestronglyMeasurable hm
    have hf : (fun z =>
        adaptedGaussianProduct n (fun j => a j.castSucc) z.1 *
          (⟪a (Fin.last n) z.1, z.2⟫ / Real.sqrt 2)) ∘
        (fun z : α × (Fin (n+1) → EuclideanSpace ℝ ι) =>
          ((z.1, fun j : Fin n => z.2 j.castSucc), z.2 (Fin.last n))) =
        adaptedGaussianProduct (n+1) a := by
      funext z
      exact (adaptedGaussianProduct_succ n a z).symm
    rw [hf] at he
    have hb := he.trans_le hs.2
    rw [← pow_succ] at hb
    exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

theorem adaptedGaussianProduct_integral_eq_zero {μ : Measure α} [IsProbabilityMeasure μ]
    (n : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (a : (j : Fin n) → α × (Fin j.val → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, ‖a j z‖ ≤ β) (hn : 0 < n) :
    Integrable (adaptedGaussianProduct n a)
      (μ.prod (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))) ∧
    (∫ z, adaptedGaussianProduct n a z
      ∂μ.prod (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))) = 0 := by
  have hall := adaptedGaussianProduct_memLp_bound (μ := μ) n 2 β (by norm_num) hβ a ha hab
  refine ⟨hall.1.integrable (by norm_num), ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have hi := adaptedGaussianProduct_memLp_bound (μ := μ) n 2 β (by norm_num) hβ
      (fun j => a j.castSucc) (fun j => ha j.castSucc) (fun j => hab j.castSucc)
    have hs := adaptedGaussianStep_integral_eq_zero 2 β
      ((β * Real.sqrt (2-1) / Real.sqrt 2)^n) (by norm_num) hβ (by positivity)
      (adaptedGaussianProduct n (fun j => a j.castSucc)) (a (Fin.last n))
      (measurable_adaptedGaussianProduct n _ (fun j => ha j.castSucc))
      (ha (Fin.last n)) (hab (Fin.last n)) hi.2
    have hm := gaussianProduct_last_preserving (ι := ι) μ n
    have he := integral_map hm.aemeasurable (hm.map_eq.symm ▸ hs.1.aestronglyMeasurable)
    rw [hm.map_eq] at he
    have hf : (fun z : α × (Fin (n+1) → EuclideanSpace ℝ ι) =>
        adaptedGaussianProduct n (fun j => a j.castSucc) (z.1, fun j => z.2 j.castSucc) *
          (⟪a (Fin.last n) (z.1, fun j : Fin n => z.2 j.castSucc), z.2 (Fin.last n)⟫ /
            Real.sqrt 2)) = adaptedGaussianProduct (n+1) a := by
      funext z
      exact (adaptedGaussianProduct_succ n a z).symm
    change (∫ z, adaptedGaussianProduct (n+1) a z ∂_) = 0
    simpa only [hf] using he.symm.trans hs.2

end SqrtDiffusion.Simulation
