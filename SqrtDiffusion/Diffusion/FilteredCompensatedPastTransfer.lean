import SqrtDiffusion.Diffusion.FilteredDriftConvergence
import SqrtDiffusion.Diffusion.FilteredCompensatedGaussianStep

/-! # Actual product-test convergence with any fixed measurable weight

This is the analytic input for a raw-history event at a later deterministic time.
The original initial-weight adapter's proof only needs ambient measurability of
the fixed bounded weight. Here that weaker requirement is explicit, while every
finite array, drift, density and probability remains the actual constructor.
No suffix Gaussian identity or history independence is inferred from convergence.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal

private theorem integral_tilt_difference_le {X : Type*} [MeasurableSpace X]
    (P : Measure X) (Z W F : X → ℝ) (hZ : Integrable Z P) (hW : Integrable W P)
    (hZpos : ∀ ω, 0 ≤ Z ω) (hWpos : ∀ ω, 0 ≤ W ω)
    (hF : AEStronglyMeasurable F P) (C : ℝ) (hC : ∀ ω, ‖F ω‖ ≤ C) :
    |(∫ ω, F ω ∂P.withDensity (fun ω => ENNReal.ofReal (Z ω))) -
      (∫ ω, F ω ∂P.withDensity (fun ω => ENNReal.ofReal (W ω)))| ≤
        C * ∫ ω, |Z ω-W ω| ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hZ.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F,
    integral_withDensity_eq_integral_toReal_smul₀ hW.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  simp only [ENNReal.toReal_ofReal (hZpos _), ENNReal.toReal_ofReal (hWpos _), smul_eq_mul]
  have hZF := hZ.mul_bdd hF (Eventually.of_forall hC)
  have hWF := hW.mul_bdd hF (Eventually.of_forall hC)
  rw [← integral_sub hZF hWF, ← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae (hZF.sub hWF).abs (((hZ.sub hW).abs).const_mul C)
  apply Eventually.of_forall
  intro ω
  change |Z ω * F ω-W ω * F ω| ≤ C * |Z ω-W ω|
  rw [← sub_mul, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg _)

private theorem finite_drift_subsequence {X J E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E] (Qt : Measure X) (S : Finset J)
    (g : ℕ → J → X → E) (v : J → X → E)
    (hg : ∀ j ∈ S, TendstoInMeasure Qt (fun n => g n j) atTop (v j)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂Qt, ∀ j ∈ S,
      Tendsto (fun n => g (ns n) j ω) atTop (𝓝 (v j ω)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, Eventually.of_forall (by simp)⟩
  | @insert j S hj ih =>
    obtain ⟨ns, hns, hs⟩ := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk))
    obtain ⟨ms, hms, hm⟩ := ((hg j (Finset.mem_insert_self _ _)).comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns ∘ ms, hns.comp hms, ?_⟩
    filter_upwards [hs, hm] with ω hsω hmω
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hmω
    · exact (hsω k hk).comp hms.tendsto_atTop

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- Finite products of actual compensated-increment bounded continuous tests pass
from literal finite exponential tilts to the constructed terminal tilt, retaining
the same arbitrary bounded ambient-measurable weight. Observation times may repeat or be unordered;
the empty product is allowed. -/
theorem tendsto_integral_filteredCompensated_measurable_product_test
    (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (F) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (hcoeff : ∀ n j, Measurable[F (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j ω, ‖coeff n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × (Ω),
      ‖filteredPredictableField (times n) (coeff n) p.1 p.2 - intervalZero Theta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod Q)) atTop (𝓝 (0:ℝ)))
    (lambda : ℝ) (M : ℕ) (obs : Fin (M+1) → Icc a b)
    (f : Ω → ℝ) (hf : Measurable f)
    (Mbound : ℝ) (hMbound : ∀ ω, ‖f ω‖ ≤ Mbound)
    (φ : Fin M → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ j, Continuous (φ j))
    (C : Fin M → ℝ) (hC : ∀ j x, ‖φ j x‖ ≤ C j) :
    Tendsto (fun n => ∫ ω, f ω * ∏ j : Fin M, φ j (filteredDriverIncrement (B := B) (obs j.castSucc) (obs j.succ) ω - lambda •
      ((∫ u in Icc a (obs j.succ).val, filteredPredictableField (times n) (coeff n) u ω) -
        (∫ u in Icc a (obs j.castSucc).val, filteredPredictableField (times n) (coeff n) u ω)))
      ∂Q.withDensity (fun ω => ENNReal.ofReal
        (filteredPredictableExponential (B := B) (times n) (coeff n) lambda (Fin.last (N n)) ω)))
      atTop (𝓝 (∫ ω, f ω * ∏ j : Fin M, φ j (filteredDriverIncrement (B := B) (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω)))
        ∂filteredEndpointTiltedMeasure hB Theta hTheta hK hbound lambda)) := by
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  let Qt := filteredEndpointTiltedMeasure hB Theta hTheta hK hbound lambda
  let Z := filteredEndpointExponential hB Theta hTheta hK hbound lambda
  let Zn := fun n => filteredPredictableExponential (B := B) (times n) (coeff n) lambda (Fin.last (N n))
  let dn := fun n (r : Icc a b) ω => ∫ u in Icc a r.val, filteredPredictableField (times n) (coeff n) u ω
  let d := fun (r : Icc a b) ω => ∫ u in Icc a r.val, intervalZero Theta u ω
  let Tn := fun n ω => f ω * ∏ j : Fin M, φ j (filteredDriverIncrement (B := B) (obs j.castSucc) (obs j.succ) ω - lambda • (dn n (obs j.succ) ω-dn n (obs j.castSucc) ω))
  let T := fun ω => f ω * ∏ j : Fin M, φ j (filteredDriverIncrement (B := B) (obs j.castSucc) (obs j.succ) ω-lambda • (d (obs j.succ) ω-d (obs j.castSucc) ω))
  have hdn (n : ℕ) (r : Icc a b) : Measurable (dn n r) :=
    (measurable_filteredPredictableField (times n) (coeff n) (hcoeff n)).stronglyMeasurable.integral_prod_left.measurable
  have hd (r : Icc a b) : Measurable (d r) :=
    (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)).stronglyMeasurable.integral_prod_left.measurable
  have hb (r : Icc a b) : Measurable (fun ω => B ω r) :=
    (ContinuousMap.measurable_eval r).comp hB.measurable
  have hTn (n : ℕ) : Measurable (Tn n) := by
    apply hf.mul
    apply Finset.measurable_prod
    intro j _
    exact (hφ j).measurable.comp (((hb _).sub (hb _)).sub
      ((hdn n _).sub (hdn n _) |>.const_smul lambda))
  have hTB (n : ℕ) (ω : Ω) : ‖Tn n ω‖ ≤ Mbound * ∏ j, C j := by
    dsimp only [Tn];rw [norm_mul, norm_prod]
    apply mul_le_mul (hMbound ω) _ (by positivity) ((norm_nonneg _).trans (hMbound ω))
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hC j _)
  let _ := isProbabilityMeasure_filteredEndpointTiltedMeasure hB Theta hTheta hK hbound lambda
  have hdr (r : Icc a b) := tendstoInMeasure_filteredPredictableDrift_tilted hB Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda r
  have htest : Tendsto (fun n => ∫ ω, Tn n ω ∂Qt) atTop (𝓝 (∫ ω, T ω ∂Qt)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hlim⟩ := finite_drift_subsequence Qt Finset.univ
      (fun n j => dn (ns n) (obs j)) (fun j => d (obs j))
      (fun j _ => (hdr (obs j)).comp hns)
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => Mbound * ∏ j, C j)
      (fun n => (hTn _).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hTB _)) ?_⟩
    filter_upwards [hlim] with ω hω
    apply tendsto_const_nhds.mul
    apply tendsto_finsetProd
    intro j _
    exact (hφ j).continuousAt.tendsto.comp (tendsto_const_nhds.sub
      (((hω j.succ (Finset.mem_univ _)).sub (hω j.castSucc (Finset.mem_univ _))).const_smul lambda))
  have hZn (n : ℕ) : Integrable (Zn n) P :=
    (hB.finiteExponential_mass (times n) (htimes n) (coeff n) (hcoeff n) lambda (Fin.last (N n))).1
  have hZ := (filteredEndpointExponential_normalization hB Theta hTheta hK hbound lambda).1
  have hconv := tendstoInMeasure_filteredEndpointExponential hB Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda
  have hm := hB.finiteExponential_limit_mass N times htimes coeff hcoeff
    lambda K hK hcb hfirst (fun n => Fin.last (N n)) _ hconv
  have he (n : ℕ) : (eLpNorm (Zn n - Z) 1 P).toReal = ∫ ω, |Zn n ω-Z ω| ∂P := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hZn n).sub hZ).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hZn n).sub hZ),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)];rfl
  have hL1 : Tendsto (fun n => ∫ ω, |Zn n ω-Z ω| ∂P) atTop (𝓝 (0:ℝ)) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp hm.2.1
    change Tendsto (fun n => (eLpNorm (Zn n-Z) 1 P).toReal) atTop (𝓝 (0:ℝ)) at h
    simpa only [he] using h
  have herr : Tendsto (fun n => (∫ ω, Tn n ω ∂P.withDensity (fun ω => ENNReal.ofReal (Zn n ω))) -
      (∫ ω, Tn n ω ∂Qt)) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero_norm _ (by simpa using hL1.const_mul (Mbound * ∏ j, C j))
    intro n
    exact integral_tilt_difference_le P (Zn n) Z (Tn n) (hZn n) hZ
      (fun ω => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le) (hTn n).aestronglyMeasurable (Mbound * ∏ j, C j) (hTB n)
  have h := herr.add htest
  simpa only [sub_add_cancel, zero_add] using h

end SqrtDiffusion.Diffusion
