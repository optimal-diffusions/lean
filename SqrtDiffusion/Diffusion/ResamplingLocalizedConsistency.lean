import SqrtDiffusion.Diffusion.ResamplingCellOscillation
import SqrtDiffusion.Diffusion.ResamplingCoefficientMoments
import SqrtDiffusion.Diffusion.ReverseDriftTimeModulus

/-! # Fixed-radius deterministic control of the actual forcing error -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Preorder Filter
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × Brownian.VectorPath a b ι) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The compact-ball event supplies every node's drift bound; no node-law assertion is needed. -/
theorem norm_resamplingForcingErrorPath_le_localized (hprior : MemLp id 2 prior)
    {eta delta K C w R A : ℝ} (heta : 0 ≤ eta) (hd : 0 < delta) (hab : a ≤ b) (hN : 0 < N)
    (hcover : b = a+(N:ℝ)*delta) (times : Fin (N+1) → Icc a b)
    (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta) (h : History N)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hpost : ∀ k : Fin (N+1),
      ‖cellPartialSum (fun i => resamplingPosteriorStep prior eta delta times i h) k‖ ≤ A)
    (hZ : ‖resamplingInterpolationPath eta delta hab times h‖ ≤ R)
    (hdrift : ∀ u ∈ Icc a b, ∀ z : E, ‖z‖ ≤ R → ‖reverseDrift prior eta u z‖ ≤ C)
    (hspace : ∀ u ∈ Icc a b, ∀ z z' : E, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖reverseDrift prior eta u z-reverseDrift prior eta u z'‖ ≤ K*‖z-z'‖)
    (htime : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ z : E, ‖z‖ ≤ R → |u-v| ≤ delta →
      ‖reverseDrift prior eta u z-reverseDrift prior eta v z‖ ≤ w) :
    ‖resamplingForcingErrorPath prior hprior eta delta hab times h‖ ≤
      (1+2*(b-a)*K)*A+(1+(b-a)*K)*(∑ i : Fin N, ‖resamplingCoefficientError prior eta delta times i h‖)+
      2*|resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)| * ‖(recordedBase N h).2‖+
      (b-a)*K*Real.sqrt (2*eta)*continuousPathModulus delta (recordedBase N h).2+
      (b-a)*(K*delta*C+w) := by
  let V := ∑ i : Fin N, ‖resamplingCoefficientError prior eta delta times i h‖
  let B := continuousPathModulus delta (recordedBase N h).2
  let osc := delta*C+V+2*A+Real.sqrt (2*eta)*B
  have hA : 0 ≤ A := by simpa only [cellPartialSum_zero,norm_zero] using hpost 0
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB : 0 ≤ B := continuousPathModulus_nonneg _ _
  have hosc : 0 ≤ osc := by dsimp [osc]; positivity
  have hcell (i : Fin N) (u : ℝ) (hu : u ∈ Icc (times i.castSucc).val (times i.succ).val) :
      ‖forcingExtension hab (resamplingInterpolationPath eta delta hab times h) u-
        resamplingNodeState eta delta times i.castSucc h‖ ≤ osc := by
    have hub : u ∈ Icc a b := ⟨(times i.castSucc).2.1.trans hu.1,hu.2.trans (times i.succ).2.2⟩
    let t : Icc a b := ⟨u,hub⟩
    have hz : ‖resamplingNodeState eta delta times i.castSucc h‖ ≤ R := by
      rw [← resamplingInterpolationPath_node hd hab times htimes h i.castSucc]
      exact ((resamplingInterpolationPath eta delta hab times h).norm_coe_le_norm _).trans hZ
    have hf := hdrift (times i.castSucc).val (times i.castSucc).2 _ hz
    have hc : ‖resamplingCoefficientError prior eta delta times i h‖ ≤ V :=
      Finset.single_le_sum (fun j _ => norm_nonneg (resamplingCoefficientError prior eta delta times j h)) (Finset.mem_univ i)
    rw [forcingExtension_of_mem hab _ hub]
    have hh := norm_resamplingInterpolationPath_sub_node_le prior heta hd hab times htimes h hpost i t hu
    exact hh.trans (by dsimp [osc,B]; nlinarith [mul_le_mul_of_nonneg_left hf hd.le])
  have hh := norm_resamplingForcingErrorPath_le prior hprior hd hab hN hcover times htimes h
    hK hw hosc hpost hZ hspace htime hcell
  apply hh.trans_eq
  dsimp [osc,V,B]
  ring

/-- Actual compact-cylinder constants and the original time modulus are all derived.
The posterior maximum bound remains only an honest deterministic event input here. -/
theorem exists_eventually_resamplingForcingError_bound (hprior : MemLp id 2 prior)
    (eta : ℝ) (heta : 0 ≤ eta) (hab : a < b) (R : ℝ) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ w > 0, ∀ᶠ n in atTop,
      ∀ A : ℝ, ∀ h : History (2^n),
      (∀ k : Fin (2^n+1), ‖cellPartialSum (fun i => resamplingPosteriorStep prior eta
        (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h) k‖ ≤ A) →
      ‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖ ≤ R →
      ‖resamplingForcingErrorPath prior hprior eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖ ≤
        (1+2*(b-a)*K)*A+(1+(b-a)*K)*resamplingCoefficientVariation prior eta hab.le n h+
        2*|resamplingNoiseCoefficient eta (dyadicMeshWidth a b n)-Real.sqrt (2*eta)| * ‖(recordedBase (2^n) h).2‖+
        (b-a)*K*Real.sqrt (2*eta)*continuousPathModulus (dyadicMeshWidth a b n) (recordedBase (2^n) h).2+
        (b-a)*(K*dyadicMeshWidth a b n*C+w) := by
  obtain ⟨K,hK,hspace⟩ := exists_reverseDrift_uniform_norm_sub_bound prior hprior eta a b R
  obtain ⟨C,hC,hdrift⟩ := exists_reverseDrift_compact_bound prior hprior eta a b R
  refine ⟨K,C,hK,hC,?_⟩
  intro w hw
  filter_upwards [eventually_reverseDrift_time_modulus prior hprior eta a b R hw] with n hn
  intro A h hpost hZ
  have htimes (i : Fin (2^n+1)) : (dyadicResamplingTimes hab.le n i).val =
      a+(i.val:ℝ)*dyadicMeshWidth a b n := by
    change dyadicMeshPoint a b n i.val = _
    unfold dyadicMeshPoint dyadicMeshWidth
    ring
  have hcover : b = a+((2^n:ℕ):ℝ)*dyadicMeshWidth a b n := by
    have hh := sum_dyadicMeshWidth a b n
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    linarith
  apply norm_resamplingForcingErrorPath_le_localized prior hprior heta (show 0 < dyadicMeshWidth a b n by unfold dyadicMeshWidth; positivity)
    hab.le (pow_pos (by norm_num) n) hcover (dyadicResamplingTimes hab.le n) htimes h hK hC hw.le hpost hZ
  · intro u hu z hz
    exact hdrift u hu z (by simpa using hz)
  · intro u hu z z' hz hz'
    exact hspace u hu z (by simpa using hz) z' (by simpa using hz')
  · exact hn

end SqrtDiffusion.Diffusion
