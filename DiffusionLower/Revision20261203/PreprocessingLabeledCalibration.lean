import DiffusionLower.Revision20261203.PreprocessingHammingCenters
import DiffusionLower.Revision20261203.PreprocessingSignRecognition
import DiffusionLower.Dense.Grid

/-! Physical half-cube centers and concrete smooth cutoffs from
Remark 3.8; neither the separation nor the number of centers is a
black-box theorem assumption in the eventual hard family. -/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

theorem labeled_half_cube_centers {r L : ℕ} (hr : 0<r) (hCard : (L:ℝ)≤(41/40:ℝ)^r) :
    ∃ c : Fin L → Euc r,
      (∀ j i, c j i = 1/2 ∨ c j i = -1/2) ∧
      (∀ j, ‖c j‖=Real.sqrt r/2) ∧
      (∀ i j, ‖c i-c j‖≤Real.sqrt r) ∧
      (∀ i j, i≠j → (r:ℝ)/4≤‖c i-c j‖^2) := by
  classical
  obtain ⟨S,hSep,hS⟩ := exists_many_hamming_centers hr
  have hN : L≤S.card := by exact_mod_cast hCard.trans hS
  have hNC : L≤Fintype.card S := by simpa only [Fintype.card_coe] using hN
  let e : Fin L ↪ S := (Fin.castLEEmb hNC).trans (Fintype.equivFin S).symm.toEmbedding
  let c := fun i => signCenter (1/4:ℝ) (e i).val
  have hSq : Real.sqrt (1/4:ℝ)=1/2 := by
    norm_num
  have hNorm (i : Fin L) : ‖c i‖=Real.sqrt r/2 := by
    have h := signCenter_norm_sq (by norm_num : (0:ℝ)≤1/4) (e i).val
    have hh : (Real.sqrt r/2)^2=(1/4:ℝ)*r := by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans hh.symm)
  refine ⟨c,?_,hNorm,?_,?_⟩
  · intro j i
    let B := (e j).val i
    change (if B then Real.sqrt (1/4:ℝ) else -Real.sqrt (1/4:ℝ))=1/2 ∨
      (if B then Real.sqrt (1/4:ℝ) else -Real.sqrt (1/4:ℝ))= -1/2
    rw [hSq]
    cases B <;> norm_num
  · intro i j
    exact (norm_sub_le _ _).trans_eq (by rw [hNorm,hNorm]; ring)
  · intro i j hij
    have h := hSep _ (e i).2 _ (e j).2 (fun H => hij (e.injective (Subtype.ext H)))
    have hN' : (r:ℝ) ≤ 4*(hammingDist (e i).val (e j).val:ℝ) := by exact_mod_cast h
    unfold c
    rw [signCenter_dist_sq (by norm_num : (0:ℝ)≤1/4)]
    linarith only [hN']

def concreteLabeledSpatialGate (w : ℝ) : ℝ := Dense.cutoff (4*w-1)
def concreteLabeledTimeGate (T t : ℝ) : ℝ := 1-Dense.cutoff (t/(2*T))

theorem concreteLabeledSpatialGate_smooth : ContDiff ℝ ∞ concreteLabeledSpatialGate := by
  unfold concreteLabeledSpatialGate
  exact Dense.contDiff_cutoff.comp (by fun_prop)

theorem concreteLabeledTimeGate_smooth (T : ℝ) : ContDiff ℝ ∞ (concreteLabeledTimeGate T) := by
  unfold concreteLabeledTimeGate
  exact contDiff_const.sub (Dense.contDiff_cutoff.comp (by fun_prop))

theorem concreteLabeledSpatialGate_zero {x : ℝ} (hx : x≤1/2) : concreteLabeledSpatialGate x=0 :=
  Dense.cutoff_of_le_one (by linarith)

theorem concreteLabeledSpatialGate_one {x : ℝ} (hx : 3/4≤x) : concreteLabeledSpatialGate x=1 :=
  Dense.cutoff_of_two_le (by linarith)

theorem concreteLabeledSpatialGate_unit (x : ℝ) : concreteLabeledSpatialGate x∈Icc (0:ℝ) 1 :=
  ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩

theorem concreteLabeledTimeGate_one {T t : ℝ} (hT : 0<T) (ht : t≤2*T) :
    concreteLabeledTimeGate T t=1 := by
  unfold concreteLabeledTimeGate
  rw [Dense.cutoff_of_le_one,sub_zero]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<2*T)).2 (by simpa only [one_mul] using ht)

theorem concreteLabeledTimeGate_zero {T t : ℝ} (hT : 0<T) (ht : 4*T≤t) :
    concreteLabeledTimeGate T t=0 := by
  unfold concreteLabeledTimeGate
  rw [Dense.cutoff_of_two_le,sub_self]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2*T)).2 (by linarith only [ht])

theorem concreteLabeledTimeGate_unit (T t : ℝ) : concreteLabeledTimeGate T t∈Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 (Dense.cutoff_le_one _),sub_le_self _ (Dense.cutoff_nonneg _)⟩

end
end DiffusionLower.Revision20261203
