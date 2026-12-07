import SqrtDiffusion.Diffusion.BrownianDriftConvergence

/-! # Actual finite-product compensated-test transfer

Finite products of bounded continuous tests of Brownian increments minus the actual integrated
drift pass from literal finite exponential tilts to the constructed terminal
tilt. The same bounded original initial-history weight is retained throughout.
Density L1 convergence controls the varying measure; drift convergence under
the fixed terminal tilt and dominated convergence control the varying test.
No Gaussian identity or transformed-process adaptedness is asserted.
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
    [PseudoMetricSpace E] (Q : Measure X) (S : Finset J)
    (g : ℕ → J → X → E) (v : J → X → E)
    (hg : ∀ j ∈ S, TendstoInMeasure Q (fun n => g n j) atTop (v j)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂Q, ∀ j ∈ S,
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

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Finite products of actual compensated-increment bounded continuous tests pass
from literal finite exponential tilts to the constructed terminal tilt, retaining
the same initial raw-history weight. Observation times may repeat or be unordered;
the empty product is allowed. -/
theorem tendsto_integral_brownianCompensated_product_test
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hcoeff : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j ω, ‖coeff n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × (H × VectorPath a b ι),
      ‖brownianPredictableField (times n) (coeff n) p.1 p.2 - intervalZero Theta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι)))) atTop (𝓝 (0:ℝ)))
    (lambda : ℝ) (M : ℕ) (obs : Fin (M+1) → Icc a b)
    (f : H × VectorPath a b ι → ℝ) (hf : Measurable[brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖ ≤ F)
    (φ : Fin M → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ j, Continuous (φ j))
    (C : Fin M → ℝ) (hC : ∀ j x, ‖φ j x‖ ≤ C j) :
    Tendsto (fun n => ∫ ω, f ω * ∏ j : Fin M, φ j (brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
      ((∫ u in Icc a (obs j.succ).val, brownianPredictableField (times n) (coeff n) u ω) -
        (∫ u in Icc a (obs j.castSucc).val, brownianPredictableField (times n) (coeff n) u ω)))
      ∂(μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)) ω)))
      atTop (𝓝 (∫ ω, f ω * ∏ j : Fin M, φ j (brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda •
        ((∫ u in Icc a (obs j.succ).val, intervalZero Theta u ω) -
          (∫ u in Icc a (obs j.castSucc).val, intervalZero Theta u ω)))
        ∂brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  let Zn := fun n => brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n))
  let dn := fun n (r : Icc a b) ω => ∫ u in Icc a r.val, brownianPredictableField (times n) (coeff n) u ω
  let d := fun (r : Icc a b) ω => ∫ u in Icc a r.val, intervalZero Theta u ω
  let Tn := fun n ω => f ω * ∏ j : Fin M, φ j (brownianIncrement (obs j.castSucc) (obs j.succ) ω - lambda • (dn n (obs j.succ) ω-dn n (obs j.castSucc) ω))
  let T := fun ω => f ω * ∏ j : Fin M, φ j (brownianIncrement (obs j.castSucc) (obs j.succ) ω-lambda • (d (obs j.succ) ω-d (obs j.castSucc) ω))
  have hfg : Measurable f := hf.mono ((brownianHistoryFiltration hab).le ⟨a, le_rfl, hab⟩) le_rfl
  have hdn (n : ℕ) (r : Icc a b) : Measurable (dn n r) :=
    (measurable_brownianPredictableField hab (times n) (coeff n) (hcoeff n)).stronglyMeasurable.integral_prod_left.measurable
  have hd (r : Icc a b) : Measurable (d r) :=
    (measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)).stronglyMeasurable.integral_prod_left.measurable
  have hb (r : Icc a b) : Measurable (brownianValue (H:=H) (ι:=ι) r) :=
    (measurable_brownianValue_at hab (s:=r) (t:=r) le_rfl).mono ((brownianHistoryFiltration hab).le r) le_rfl
  have hTn (n : ℕ) : Measurable (Tn n) := by
    apply hfg.mul
    apply Finset.measurable_prod
    intro j _
    exact (hφ j).measurable.comp (((hb _).sub (hb _)).sub
      ((hdn n _).sub (hdn n _) |>.const_smul lambda))
  have hTB (n : ℕ) (ω : H × VectorPath a b ι) : ‖Tn n ω‖ ≤ F * ∏ j, C j := by
    dsimp only [Tn];rw [norm_mul, norm_prod]
    apply mul_le_mul (hF ω) _ (by positivity) ((norm_nonneg _).trans (hF ω))
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hC j _)
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hdr (r : Icc a b) := tendstoInMeasure_brownianPredictableDrift_tilted hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda r
  have htest : Tendsto (fun n => ∫ ω, Tn n ω ∂Q) atTop (𝓝 (∫ ω, T ω ∂Q)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hlim⟩ := finite_drift_subsequence Q Finset.univ
      (fun n j => dn (ns n) (obs j)) (fun j => d (obs j))
      (fun j _ => (hdr (obs j)).comp hns)
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => F * ∏ j, C j)
      (fun n => (hTn _).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hTB _)) ?_⟩
    filter_upwards [hlim] with ω hω
    apply tendsto_const_nhds.mul
    apply tendsto_finsetProd
    intro j _
    exact (hφ j).continuousAt.tendsto.comp (tendsto_const_nhds.sub
      (((hω j.succ (Finset.mem_univ _)).sub (hω j.castSucc (Finset.mem_univ _))).const_smul lambda))
  have hZn (n : ℕ) : Integrable (Zn n) P :=
    (brownianPredictableExponential_mass hab μ (times n) (htimes n) (coeff n) (hcoeff n) lambda (Fin.last (N n))).1
  have hZ := (brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda).1
  have hconv := tendstoInMeasure_brownianEndpointExponential hab μ Theta hTheta hK hbound
    N times htimes coeff hcoeff hcb hL2 lambda
  have hm := brownianPredictableExponential_limit_mass hab μ N times htimes coeff hcoeff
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
      (∫ ω, Tn n ω ∂Q)) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero_norm _ (by simpa using hL1.const_mul (F * ∏ j, C j))
    intro n
    exact integral_tilt_difference_le P (Zn n) Z (Tn n) (hZn n) hZ
      (fun ω => (brownianPredictableExponential_pos _ _ _ _ ω).le)
      (fun _ => (Real.exp_pos _).le) (hTn n).aestronglyMeasurable (F * ∏ j, C j) (hTB n)
  have h := herr.add htest
  simpa only [sub_add_cancel, zero_add] using h

end SqrtDiffusion.Diffusion
