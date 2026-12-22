import DiffusionLower.Revision20261203.PreprocessingSineSingleFlip
import DiffusionLower.Revision20261203.PreprocessingSineActualCoordinates

/-! True iid training observations for the small-smoothing family.
For each realization the one clean Gaussian label chooses the only
hidden sine parameter read by the simulator. Independent terminal
Gaussian noise does not add any parameter reads. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {r N : ℕ}

abbrev SineTrainingLatent (r : ℕ) := Euc r × (ℝ × ℝ)

def sineTrainingLatentLaw (r : ℕ) : Measure (SineTrainingLatent r) :=
  (stdGaussian (Euc r)).prod ((gaussianReal 0 1).prod unitUniform)

instance sineTrainingLatentLaw_probability : IsProbabilityMeasure (sineTrainingLatentLaw r) :=
  inferInstanceAs (IsProbabilityMeasure ((stdGaussian (Euc r)).prod ((gaussianReal 0 1).prod unitUniform)))

def sineCleanTraining (h : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ)
    (u : SineTrainingLatent r) : Euc r × ℝ :=
  (u.1,singleNormalFlip (orthantSineRatio h sg freq u.1) u.2)

theorem sineCleanTraining_measurable (h : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    Measurable (sineCleanTraining h sg freq) := by
  let W := SineTrainingLatent r
  let z : W → Euc r := Prod.fst
  let y : W → ℝ := Prod.fst ∘ Prod.snd
  let u : W → ℝ := Prod.snd ∘ Prod.snd
  let V : Euc r × ℝ → ℝ := fun p => orthantSineRatio h sg freq p.1 p.2
  let A : W → Euc r × ℝ := fun p => (z p,y p)
  let F : W → ℝ := V ∘ A
  have hZ : Measurable z := measurable_fst
  have hY : Measurable y := measurable_fst.comp measurable_snd
  have hU : Measurable u := measurable_snd.comp measurable_snd
  have hA : Measurable A := hZ.prodMk hY
  have hV : Measurable V := orthantSineRatio_measurable h sg freq
  have hF : Measurable F := hV.comp hA
  let E : Set W := {p | u p≤F p/2}
  have hE : MeasurableSet E := measurableSet_le hU (hF.div_const 2)
  let out : W → ℝ := fun p => if u p≤F p/2 then y p else -y p
  have hOut : Measurable out := hY.ite hE hY.neg
  change Measurable (fun p : W => (z p,out p))
  exact hZ.prodMk hOut

theorem sineCleanTraining_law {h : ℝ} (hh : 0<h) (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    (sineTrainingLatentLaw r).map (sineCleanTraining h sg freq) = orthantSinePrior h sg freq := by
  let G := stdGaussian (Euc r)
  let H := gaussianReal 0 1
  let L := H.prod unitUniform
  let out := sineCleanTraining h sg freq
  have ho : Measurable out := sineCleanTraining_measurable h sg freq
  let F := fun p : Euc r × ℝ => ENNReal.ofReal (orthantSineRatio h sg freq p.1 p.2)
  have hF : Measurable F := (orthantSineRatio_measurable h sg freq).ennreal_ofReal
  ext E hE
  rw [Measure.map_apply ho hE,orthantSinePrior,withDensity_apply _ hE,← lintegral_indicator hE,
    lintegral_prod _ (hF.indicator hE).aemeasurable]
  change (G.prod L) (out ⁻¹' E) = _
  rw [Measure.prod_apply (ho hE)]
  apply lintegral_congr
  intro z
  let Dz := Prod.mk z ⁻¹' E
  have hDz : MeasurableSet Dz := measurable_prodMk_left hE
  let v := orthantSineRatio h sg freq z
  have hv : Measurable v := by
    let V : Euc r × ℝ → ℝ := fun p => orthantSineRatio h sg freq p.1 p.2
    have hV : Measurable V := orthantSineRatio_measurable h sg freq
    change Measurable (V ∘ Prod.mk z)
    exact hV.comp measurable_prodMk_left
  have hL : L.map (singleNormalFlip v)=H.withDensity (fun x => ENNReal.ofReal (v x)) := by
    apply singleNormalFlip_law v hv
    · intro x
      exact (by norm_num : (0:ℝ)≤1/2).trans (orthantSineRatio_interval hh sg freq z x).1
    · intro x
      exact (orthantSineRatio_interval hh sg freq z x).2.trans (by norm_num)
    · intro x
      unfold v orthantSineRatio
      simp only [mul_neg,sin_neg,mul_neg,Finset.sum_neg_distrib]
      ring
  have he := congrArg (fun μ : Measure ℝ => μ Dz) hL
  rw [Measure.map_apply (singleNormalFlip_measurable hv) hDz,withDensity_apply _ hDz,
    ← lintegral_indicator hDz] at he
  refine he.trans ?_
  apply lintegral_congr
  intro x
  by_cases H : (z,x)∈E
  · rw [indicator_of_mem H,indicator_of_mem (show x∈Dz from H)]
  · rw [indicator_of_notMem H,indicator_of_notMem (show x∉Dz from H)]

theorem sine_clean_training_reads_only_trueOrthant {h : ℝ} (hh : 0<h)
    (sg sg' : Orthant r → Bool) (freq freq' : Orthant r → ℝ) (u : SineTrainingLatent r)
    (hs : sg (trueOrthant u.1)=sg' (trueOrthant u.1))
    (hf : freq (trueOrthant u.1)=freq' (trueOrthant u.1)) :
    sineCleanTraining h sg freq u = sineCleanTraining h sg' freq' u := by
  have hEq (x : ℝ) : orthantSineRatio h sg freq u.1 x = orthantSineRatio h sg' freq' u.1 x := by
    unfold orthantSineRatio
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=trueOrthant u.1
    · subst j
      rw [hs,hf]
    · rw [orthantMask_eq_zero_of_other hh _ hj,zero_mul,zero_mul,zero_mul,zero_mul]
  unfold sineCleanTraining
  rw [funext hEq]

abbrev SineNoisyTrainingLatent (r : ℕ) := SineTrainingLatent r × (Euc r × ℝ)

def sineNoisyTrainingLatentLaw (r : ℕ) : Measure (SineNoisyTrainingLatent r) :=
  (sineTrainingLatentLaw r).prod ((stdGaussian (Euc r)).prod (gaussianReal 0 1))

def sineNoisyTraining (h δ : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ)
    (u : SineNoisyTrainingLatent r) : Euc r × ℝ :=
  splitSineNoising δ (sineCleanTraining h sg freq u.1,u.2)

theorem sineNoisyTraining_measurable (h δ : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    Measurable (sineNoisyTraining h δ sg freq) := by
  have hG : Measurable (splitSineNoising (r:=r) δ) := by unfold splitSineNoising; fun_prop
  exact hG.comp ((sineCleanTraining_measurable h sg freq).prodMap measurable_id)

theorem sine_noisy_training_actual_law {h : ℝ} (hh : 0<h) (δ : ℝ)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    (sineNoisyTrainingLatentLaw r).map (sineNoisyTraining h δ sg freq) =
      (smoothed (physicalSinePrior h sg freq) δ).map physicalSineCoordinates := by
  have hG : Measurable (splitSineNoising (r:=r) δ) := by unfold splitSineNoising; fun_prop
  have hF := sineCleanTraining_measurable h sg freq
  rw [true_smoothed_sine_coordinates h hh sg freq δ,← sineCleanTraining_law hh,
    ← show ((stdGaussian (Euc r)).prod (gaussianReal 0 1)).map id=
      (stdGaussian (Euc r)).prod (gaussianReal 0 1) from Measure.map_id,
    Measure.map_prod_map _ _ hF measurable_id,Measure.map_map hG (hF.prodMap measurable_id)]
  rfl

theorem sine_noisy_training_reads_only_clean_orthant {h : ℝ} (hh : 0<h) (δ : ℝ)
    (sg sg' : Orthant r → Bool) (freq freq' : Orthant r → ℝ) (u : SineNoisyTrainingLatent r)
    (hs : sg (trueOrthant u.1.1)=sg' (trueOrthant u.1.1))
    (hf : freq (trueOrthant u.1.1)=freq' (trueOrthant u.1.1)) :
    sineNoisyTraining h δ sg freq u = sineNoisyTraining h δ sg' freq' u := by
  unfold sineNoisyTraining
  rw [sine_clean_training_reads_only_trueOrthant hh sg sg' freq freq' u.1 hs hf]

end
end DiffusionLower.Revision20261203
