import SqrtDiffusion.Legacy.Diffusion.DyadicQuadraticEnergy
import SqrtDiffusion.Legacy.Diffusion.ReverseDyadicPathIncrements
import SqrtDiffusion.Legacy.Diffusion.QuadraticTail
import SqrtDiffusion.Channel.CompactTestTaylor

/-! # The actual compact C² Taylor remainder tends to zero in L1

The bad event is the literal maximal state increment. Its mass tends to zero
under the original labelled Brownian law; the Brownian quadratic energy has a
genuine uniform second moment. Only the original initial second moment is used.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped Topology ENNReal BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseDyadicTaylorNorm (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b)
    (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), |Channel.compactTestTaylorRemainder f
    (reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω)
    (reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.succ) ω-
      reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω)|

omit [MeasurableSpace H] in
theorem reverseDyadicTaylorNorm_nonneg (f : EuclideanSpace ℝ ι → ℝ)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) :
    0 ≤ reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [MeasurableSpace H] in
theorem reverseDyadicTaylorNorm_le {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ}
    (hb : ∀ z d, |Channel.compactTestTaylorRemainder f z d| ≤ K*‖d‖^2)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) :
    reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω ≤
      K*reverseDyadicStateEnergy prior hD hm heta hab x s t hst n ω := by
  unfold reverseDyadicTaylorNorm reverseDyadicStateEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => hb _ _)

private theorem measurable_taylor_abs {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {z d : Ω → EuclideanSpace ℝ ι} (hz : Measurable z) (hd : Measurable d) :
    Measurable (fun ω => |Channel.compactTestTaylorRemainder f (z ω) (d ω)|) :=
  continuous_abs.measurable.comp ((Channel.continuous_compactTestTaylorRemainder (ι := ι) hf).measurable.comp
    (hz.prodMk hd))

theorem measurable_reverseDyadicTaylorNorm {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hx : Measurable x) (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Measurable (reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n) := by
  have hZ (r : Icc a b) : Measurable (reverseHistoryValue prior hD hm heta hab x r) :=
    (adapted_reverseHistoryValue prior hD hm heta hab x hx r).mono
      ((brownianHistoryFiltration hab).le r) (le_refl _)
  unfold reverseDyadicTaylorNorm
  apply Finset.measurable_sum
  intro k _
  exact measurable_taylor_abs hf (hZ (dyadicMeshTime s t hst n k.castSucc))
    ((hZ (dyadicMeshTime s t hst n k.succ)).sub (hZ (dyadicMeshTime s t hst n k.castSucc)))

theorem integrable_reverseDyadicTaylorNorm (μ : Measure H) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n)
      (μ.prod (vectorPathLaw hab ι)) := by
  obtain ⟨K,_,hb⟩ := Channel.compactTestTaylorRemainder_global_bound hf hc
  apply ((integrable_reverseDyadicStateEnergy prior hD hm heta hab x μ hx hx2 s t hst n).const_mul K).mono'
    (measurable_reverseDyadicTaylorNorm prior hD hm heta hab x hf hx s t hst n).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (reverseDyadicTaylorNorm_nonneg prior hD hm heta hab x f s t hst n ω)]
  exact reverseDyadicTaylorNorm_le prior hD hm heta hab x hb s t hst n ω

/-- The actual Brownian energy on the actual exceptional event tends to zero. -/
theorem tendsto_integral_bad_dyadicBrownianEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (s t : Icc a b) (hst : s ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => ∫ ω,
      {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}.indicator
        (dyadicBrownianEnergy (ι := ι) s t hst n) ω ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 0) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let M : ℝ := Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val)
  have hM : 0 ≤ M := by dsimp [M]; have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst; positivity
  have hbound (n : ℕ) := integral_indicator_le_sqrt_mul_measureReal
    (memLp_dyadicBrownianEnergy_two (ι := ι) (H := H) hab μ s t hst n)
    (dyadicBrownianEnergy_nonneg (ι := ι) (H := H) s t hst n)
    (measurableSet_reverseDyadicMaxIncrement prior hD hm heta hab x hx s t hst n δ)
  have hupper (n : ℕ) : (∫ ω,
      {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}.indicator
        (dyadicBrownianEnergy (ι := ι) s t hst n) ω ∂P) ≤
      M*Real.sqrt (P.real {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}) := by
    apply (hbound n).trans
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hM,
      integral_dyadicBrownianEnergy_sq_le (ι := ι) (H := H) hab μ s t hst n⟩) (Real.sqrt_nonneg _)
  apply squeeze_zero (fun n => integral_nonneg (fun ω => by
    apply Set.indicator_nonneg (fun _ _ => dyadicBrownianEnergy_nonneg (ι := ι) (H := H) s t hst n _))) hupper
  simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_measureReal_reverseDyadicMaxIncrement prior hD hm heta hab x μ hx s t hst hδ)).const_mul M

omit [MeasurableSpace H] in
/-- Local C² control is used outside the literal maximal-increment event. -/
theorem reverseDyadicTaylorNorm_good_bad {f : EuclideanSpace ℝ ι → ℝ}
    {ε K δ : ℝ} (hε : 0 ≤ ε)
    (hglobal : ∀ z d, |Channel.compactTestTaylorRemainder f z d| ≤ K*‖d‖^2)
    (hlocal : ∀ z d, ‖d‖ ≤ δ → |Channel.compactTestTaylorRemainder f z d| ≤ ε*‖d‖^2)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) :
    reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω ≤
      ε*reverseDyadicStateEnergy prior hD hm heta hab x s t hst n ω+
      K*{ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}.indicator
        (reverseDyadicStateEnergy prior hD hm heta hab x s t hst n) ω := by
  classical
  by_cases hbad : δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω
  · simp only [Set.indicator,Set.mem_ofPred_eq,ite_eq_left hbad]
    exact (reverseDyadicTaylorNorm_le prior hD hm heta hab x hglobal s t hst n ω).trans
      (le_add_of_nonneg_left (mul_nonneg hε (reverseDyadicStateEnergy_nonneg prior hD hm heta hab x s t hst n ω)))
  · simp only [Set.indicator,Set.mem_ofPred_eq,ite_eq_right hbad,mul_zero,add_zero]
    unfold reverseDyadicTaylorNorm reverseDyadicStateEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    apply hlocal
    exact (norm_reverseDyadicStateIncrement_le prior hD hm heta hab x s t hst n ω k).trans (le_of_not_gt hbad)

/-- The explicit good/bad estimate retains the original quadratic energies. -/
theorem integral_reverseDyadicTaylorNorm_le (μ : Measure H) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) {ε K δ : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hglobal : ∀ z d, |Channel.compactTestTaylorRemainder f z d| ≤ K*‖d‖^2)
    (hlocal : ∀ z d, ‖d‖ ≤ δ → |Channel.compactTestTaylorRemainder f z d| ≤ ε*‖d‖^2)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∫ ω, reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) ≤
      2*(ε+K)*(∫ ω, reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω ∂μ.prod (vectorPathLaw hab ι))+
      4*eta*ε*(∫ ω, dyadicBrownianEnergy (ι := ι) s t hst n ω ∂μ.prod (vectorPathLaw hab ι))+
      4*eta*K*(∫ ω, {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}.indicator
        (dyadicBrownianEnergy (ι := ι) s t hst n) ω ∂μ.prod (vectorPathLaw hab ι)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let A := reverseDyadicDriftEnergy prior hD hm heta hab x s t n
  let B := dyadicBrownianEnergy (ι := ι) (H := H) s t hst n
  let Q := reverseDyadicStateEnergy prior hD hm heta hab x s t hst n
  let bad := {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}
  have hA := integrable_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst n
  have hB := (memLp_dyadicBrownianEnergy_two (ι := ι) (H := H) hab μ s t hst n).integrable (by norm_num)
  have hbad := measurableSet_reverseDyadicMaxIncrement prior hD hm heta hab x hx s t hst n δ
  have hI := hB.indicator hbad
  have hpoint (ω : H × VectorPath a b ι) :
      reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω ≤
        2*(ε+K)*A ω+4*eta*ε*B ω+4*eta*K*bad.indicator B ω := by
    have hq : Q ω ≤ 2*A ω+4*eta*B ω := reverseDyadicStateEnergy_le prior hD hm heta hab x s t hst n ω
    have hi : bad.indicator Q ω ≤ 2*A ω+4*eta*bad.indicator B ω := by
      by_cases he : ω ∈ bad
      · simpa only [Set.indicator_of_mem he] using hq
      · simp only [Set.indicator_of_notMem he,mul_zero,add_zero]
        exact mul_nonneg (by norm_num) (dyadicDriftEnergy_nonneg _ _ _ _)
    have hg := reverseDyadicTaylorNorm_good_bad prior hD hm heta hab x hε hglobal hlocal s t hst n ω
    have hq' := mul_le_mul_of_nonneg_left hq hε
    have hi' := mul_le_mul_of_nonneg_left hi hK
    change _ ≤ ε*Q ω+K*bad.indicator Q ω at hg
    nlinarith
  have hi := integral_mono (integrable_reverseDyadicTaylorNorm prior hD hm heta hab x μ hf hc hx hx2 s t hst n)
    (((hA.const_mul (2*(ε+K))).add (hB.const_mul (4*eta*ε))).add (hI.const_mul (4*eta*K))) hpoint
  simp only [Pi.add_apply] at hi
  have he₁ := integral_add ((hA.const_mul (2*(ε+K))).add (hB.const_mul (4*eta*ε))) (hI.const_mul (4*eta*K))
  have he₂ := integral_add (hA.const_mul (2*(ε+K))) (hB.const_mul (4*eta*ε))
  simp only [Pi.add_apply] at he₁ he₂
  rw [he₁,he₂] at hi
  simpa only [integral_const_mul] using hi

/-- Actual finite-mesh Taylor remainders vanish in L1 under the original experiment. -/
theorem tendsto_integral_reverseDyadicTaylorNorm (μ : Measure H) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, reverseDyadicTaylorNorm prior hD hm heta hab x f s t hst n ω
      ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 0) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let M : ℝ := Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val)
  have hM : 0 ≤ M := by dsimp [M]; have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst; positivity
  obtain ⟨K,hK,hglobal⟩ := Channel.compactTestTaylorRemainder_global_bound hf hc
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Filter.Eventually.of_forall (fun n => hr.trans_le
      (integral_nonneg (reverseDyadicTaylorNorm_nonneg prior hD hm heta hab x f s t hst n)))
  · intro r hr
    let ε : ℝ := r/(2*(1+4*eta*M))
    have hden : 0 < 2*(1+4*eta*M) := by positivity
    have hε : 0 < ε := div_pos hr hden
    have hεeq : ε*(2*(1+4*eta*M)) = r := div_mul_cancel₀ _ (ne_of_gt hden)
    have hεsmall : 4*eta*ε*M ≤ r/2 := by nlinarith
    obtain ⟨δ,hδ,hlocal⟩ := Channel.compactTestTaylorRemainder_small_increment hf hc hε
    let tail (n : ℕ) := ∫ ω,
      {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}.indicator
        (dyadicBrownianEnergy (ι := ι) s t hst n) ω ∂P
    have ht : Tendsto (fun n => 2*(ε+K)*(∫ ω,
        reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω ∂P)+4*eta*K*tail n) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using
        ((tendsto_integral_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst).const_mul (2*(ε+K))).add
          ((tendsto_integral_bad_dyadicBrownianEnergy prior hD hm heta hab x μ hx s t hst hδ).const_mul (4*eta*K))
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)<r/2 by positivity))] with n hn
    have hb := integral_reverseDyadicTaylorNorm_le prior hD hm heta hab x μ hf hc hx hx2 hε.le hK hglobal hlocal s t hst n
    have hB := mul_le_mul_of_nonneg_left
      (integral_dyadicBrownianEnergy_le (ι := ι) (H := H) hab μ s t hst n)
      (show 0 ≤ 4*eta*ε by positivity)
    change _+4*eta*K*tail n < r/2 at hn
    change _ ≤ _+_+4*eta*K*tail n at hb
    nlinarith

end SqrtDiffusion.Diffusion
