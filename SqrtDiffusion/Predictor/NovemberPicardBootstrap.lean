import SqrtDiffusion.Predictor.NovemberPicardRecurrence
import SqrtDiffusion.Predictor.NovemberPotentialDisk

/-! On a start that passed finite retention, the actual Picard sequence
stays inside the larger potential sublevel by the weighted geometric tail. -/
noncomputable section
open MeasureTheory Set Filter SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem centeredPicardSlice_mono (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ)
    (p R : ℝ) {a b : ℝ} (hab : a ≤ b) :
    centeredPicardSlice prior s z t p a R ⊆ centeredPicardSlice prior s z t p b R := by
  intro Δ h
  exact ⟨h.1,h.2.1,h.2.2.trans (Real.exp_le_exp.mpr hab)⟩

theorem centeredPicardSlice_iff_potential (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ)
    (p ℓ R : ℝ) (hp : 0 ≤ p) (Δ : EuclideanSpace ℂ ι)
    (hi : Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
      (Channel.posterior prior s z)) :
    Δ ∈ centeredPicardSlice prior s z t p ℓ R ↔
      ‖Δ‖ ≤ R ∧ centeredPotential prior s z (t,Δ) p ≤ ℓ := by
  have hn := centeredPotential_partition_ge_one prior s z (t,Δ) hp hi
  have hpos : 0 < ∫ x, Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x)
      ∂Channel.posterior prior s z := lt_of_lt_of_le one_pos hn
  change (_ ∧ _ ∧ _) ↔ (_ ∧ Real.log _ ≤ ℓ)
  rw [Real.log_le_iff_le_exp hpos]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hi,h.2⟩⟩

section
variable (s : ℝ) (z : EuclideanSpace ℝ ι) (T : Set ℂ) (p ℓ R : ℝ)
variable {A B H : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
variable
  (hRadial : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
  (hT : ∀ t ∈ T, ‖t‖ ≤ H ∧ 0 < ((Complex.exp t)^2).re)
  (hV : ∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
    ‖centeredVelocity prior s z (t,Δ)‖ ≤ A)
  (hJ : ∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
    channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B)

include hp hA hB hH hRadial hT hV hJ in
/-- Continuity removes the separate integrability hypothesis from the
successive difference estimate for the actual recurrence. -/
theorem centeredPicardIterate_adjacent_bound_of_retained (N : ℕ)
    (hSlice : ∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R) :
    ∀ n ≤ N, ∀ t ∈ T, ‖centeredPicardIterate prior s z (n+1) t -
      centeredPicardIterate prior s z n t‖ ≤ (A*(B*H)^n)*‖t‖ := by
  have hC := continuousOn_centeredPicardIterate_retained prior s z T p ℓ R N hRadial
    (fun t ht => (hT t ht).2) hSlice (fun t ht Δ hΔ => ⟨(hJ t ht Δ hΔ).1, hV t ht Δ hΔ⟩)
  apply centeredPicardIterate_adjacent_bound prior s z T p ℓ R N hp hA hB hH hRadial hT hSlice hV hJ
  intro n hn t ht
  exact intervalIntegrable_centeredPicardIntegrand prior s z _ t T (hC n (by omega)) (hRadial t ht)
    (fun r hr => by
      have hu := hRadial t ht r hr
      exact ⟨(hT _ hu).2,(hJ _ hu _ (hSlice n hn _ hu)).1⟩)

include hp hA hB hH hRadial hT hV hJ in
/-- At a start retained through `N`, a one-unit geometric-tail allowance
keeps all future ideal iterates in the larger potential sublevel. -/
theorem centeredPicardIterate_bootstrap (N : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hq : B*H < 1) (hSize : A*H ≤ R)
    (hSlack : M*((A*H)*((B*H)^N/(1-B*H))) ≤ 1)
    (hInit : ∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p (ℓ-2) R)
    (hEnv : ∀ t ∈ T, ∀ Δ, ‖Δ‖ ≤ R →
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
        (Channel.posterior prior s z))
    (hMod : ∀ t ∈ T, ∀ Δ Δ', ‖Δ‖ ≤ R → ‖Δ'‖ ≤ R →
      |centeredPotential prior s z (t,Δ) p - centeredPotential prior s z (t,Δ') p| ≤ M*‖Δ-Δ'‖) :
    ∀ n t, t ∈ T → centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p (ℓ-1) R := by
  have hq₀ : 0 ≤ B*H := mul_nonneg hB hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    by_cases hN : n ≤ N
    · exact centeredPicardSlice_mono prior s z t p R (show ℓ-2 ≤ ℓ-1 by linarith)
        (hInit n hN t ht)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let P := centeredPicardIterate prior s z
      have hEarlier : ∀ j ≤ k, ∀ u ∈ T, P j u ∈ centeredPicardSlice prior s z u p ℓ R := by
        intro j hj u hu
        exact centeredPicardSlice_mono prior s z u p R (by linarith : ℓ-1 ≤ ℓ)
          (ih j (by omega) u hu)
      have hAdj := centeredPicardIterate_adjacent_bound_of_retained prior s z T p ℓ R
        hp hA hB hH hRadial hT hV hJ k hEarlier
      have hTail := centeredPicardIterate_tail_bound prior s z t hq₀ hq
        (show N ≤ k+1 by omega) (fun j hj => hAdj j (by omega) t ht) hA
      have hRad : ‖P (k+1) t‖ ≤ R := by
        have hi := norm_centeredPicardStep_le prior s z (P k) t (A := A)
          (fun r hr => by
            have hu := hRadial t ht r hr
            exact hV _ hu _ (hEarlier k le_rfl _ hu))
        exact hi.trans ((mul_le_mul_of_nonneg_right (hT t ht).1 hA).trans
          (by simpa only [mul_comm H A] using hSize))
      have hBase := hInit N le_rfl t ht
      have hb := ((centeredPicardSlice_iff_potential prior s z t p (ℓ-2) R hp (P N t) hBase.2.1).1 hBase).2
      have hm := hMod t ht (P (k+1) t) (P N t) hRad hBase.1
      have hδ : M*‖P (k+1) t - P N t‖ ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hTail hM).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hT t ht).1 hA) ?_) hM).trans hSlack
        positivity
      exact (centeredPicardSlice_iff_potential prior s z t p (ℓ-1) R hp
        (P (k+1) t) (hEnv t ht _ hRad)).2 ⟨hRad, by
          have hh := (le_abs_self _).trans (hm.trans hδ)
          linarith⟩
include hp hA hB hH hRadial hT hV hJ in
/-- A fully retained actual Picard sequence converges uniformly to a
continuous solution of its genuine straight-segment integral equation. -/
theorem centeredPicardIterate_uniform_fixedPoint {M : ℝ}
    (hM : 0 ≤ M) (hq : B*H < 1)
    (hAll : ∀ n t, t ∈ T → centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R)
    (hEnv : ∀ t ∈ T, ∀ Δ, ‖Δ‖ ≤ R →
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
        (Channel.posterior prior s z))
    (hMod : ∀ t ∈ T, ∀ Δ Δ', ‖Δ‖ ≤ R → ‖Δ'‖ ≤ R →
      |centeredPotential prior s z (t,Δ) p - centeredPotential prior s z (t,Δ') p| ≤ M*‖Δ-Δ'‖) :
    ∃ P : ℂ → EuclideanSpace ℂ ι,
      TendstoUniformlyOn (centeredPicardIterate prior s z) P atTop T ∧ ContinuousOn P T ∧
      (∀ t ∈ T, P t ∈ centeredPicardSlice prior s z t p ℓ R) ∧
      (∀ t ∈ T, centeredPicardStep prior s z P t = P t) := by
  classical
  let Q := centeredPicardIterate prior s z
  let q := B*H
  have hq₀ : 0 ≤ q := mul_nonneg hB hH
  have hAdj (n : ℕ) (t : ℂ) (ht : t ∈ T) : ‖Q (n+1) t - Q n t‖ ≤ (A*q^n)*‖t‖ :=
    centeredPicardIterate_adjacent_bound_of_retained prior s z T p ℓ R hp hA hB hH
      hRadial hT hV hJ n (fun k _ u hu => hAll k u hu) n le_rfl t ht
  have hcv (t : ℂ) : ∃ x : EuclideanSpace ℂ ι, t ∈ T →
      Tendsto (fun n => Q n t) atTop (𝓝 x) := by
    by_cases ht : t ∈ T
    · have hc : CauchySeq (fun n => Q n t) :=
        cauchySeq_of_le_geometric q (A*‖t‖) hq fun n => by
          rw [dist_comm, dist_eq_norm]
          exact (hAdj n t ht).trans_eq (by ring)
      obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose P hP using hcv
  have hErr (n : ℕ) (t : ℂ) (ht : t ∈ T) :
      ‖P t - Q n t‖ ≤ (A*‖t‖)*(q^n/(1-q)) := by
    apply le_of_tendsto ((hP t ht).sub_const (Q n t)).norm
    filter_upwards [eventually_ge_atTop n] with k hk
    exact centeredPicardIterate_tail_bound prior s z t hq₀ hq hk
      (fun j _ => hAdj j t ht) hA
  have hGeom (C : ℝ) : Tendsto (fun n : ℕ => C*(q^n/(1-q))) atTop (𝓝 0) := by
    simpa only [zero_div, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).div_const (1-q)).const_mul C
  have hUnif : TendstoUniformlyOn Q P atTop T := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hGeom (A*H)).eventually_lt_const hε] with n hn t ht
    rw [dist_eq_norm]
    apply (hErr n t ht).trans_lt
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT t ht).1 hA) ?_).trans_lt hn
    positivity
  have hC (n : ℕ) : ContinuousOn (Q n) T :=
    continuousOn_centeredPicardIterate_retained prior s z T p ℓ R n hRadial
      (fun t ht => (hT t ht).2) (fun k _ t ht => hAll k t ht)
      (fun t ht Δ hΔ => ⟨(hJ t ht Δ hΔ).1,hV t ht Δ hΔ⟩) n (by omega)
  have hPC : ContinuousOn P T := hUnif.continuousOn
    (Filter.Eventually.of_forall hC).frequently
  have hIn (t : ℂ) (ht : t ∈ T) : P t ∈ centeredPicardSlice prior s z t p ℓ R := by
    have hr : ‖P t‖ ≤ R := le_of_tendsto (hP t ht).norm
      (Filter.Eventually.of_forall fun n => (hAll n t ht).1)
    have hm := fun n => hMod t ht (P t) (Q n t) hr (hAll n t ht).1
    have hLe (n : ℕ) : centeredPotential prior s z (t,P t) p ≤
        ℓ+M*((A*‖t‖)*(q^n/(1-q))) := by
      have hb := hAll n t ht
      have hp' := ((centeredPicardSlice_iff_potential prior s z t p ℓ R hp (Q n t) hb.2.1).1 hb).2
      have hd := (le_abs_self _).trans ((hm n).trans (mul_le_mul_of_nonneg_left (hErr n t ht) hM))
      linarith
    have hlim : Tendsto (fun n : ℕ => ℓ+M*((A*‖t‖)*(q^n/(1-q)))) atTop (𝓝 ℓ) := by
      simpa only [mul_zero,add_zero] using ((hGeom (A*‖t‖)).const_mul M).const_add ℓ
    exact (centeredPicardSlice_iff_potential prior s z t p ℓ R hp (P t) (hEnv t ht _ hr)).2
      ⟨hr,ge_of_tendsto hlim (Filter.Eventually.of_forall hLe)⟩
  refine ⟨P,hUnif,hPC,hIn,?_⟩
  intro t ht
  let W := centeredPicardStep prior s z P t
  have hIP : IntervalIntegrable (centeredPicardIntegrand prior s z P t) volume 0 1 :=
    intervalIntegrable_centeredPicardIntegrand prior s z P t T hPC (hRadial t ht)
      (fun r hr => by
        have hu := hRadial t ht r hr
        exact ⟨(hT _ hu).2,(hJ _ hu _ (hIn _ hu)).1⟩)
  have hErrStep (n : ℕ) : ‖W-Q (n+1) t‖ ≤ (q*(A*(q^n/(1-q))))*‖t‖ := by
    have hIQ : IntervalIntegrable (centeredPicardIntegrand prior s z (Q n) t) volume 0 1 :=
      intervalIntegrable_centeredPicardIntegrand prior s z (Q n) t T (hC n) (hRadial t ht)
        (fun r hr => by
          have hu := hRadial t ht r hr
          exact ⟨(hT _ hu).2,(hJ _ hu _ (hAll n _ hu)).1⟩)
    have hs := norm_centeredPicardStep_sub_le_of_jacobian prior s z P (Q n) t hB
      (D := A*(q^n/(1-q))) (by positivity) (hT t ht).1 hIP hIQ
      (fun r hr => (hErr n _ (hRadial t ht r hr)).trans_eq (by ring))
      (fun u => centeredPicardSlice prior s z u p ℓ R)
      (fun r hr => by
        have hu := hRadial t ht r hr
        exact ⟨convex_centeredPicardSlice prior s z _ hp,hIn _ hu,hAll n _ hu,
          (hT _ hu).2,fun Δ hΔ => (hJ _ hu Δ hΔ).1,fun Δ hΔ => (hJ _ hu Δ hΔ).2⟩)
    exact hs
  have hQsucc : Tendsto (fun n => Q (n+1) t) atTop (𝓝 (P t)) :=
    (hP t ht).comp (tendsto_add_atTop_nat 1)
  have hlim := (hQsucc.const_sub W).norm
  have hb : Tendsto (fun n : ℕ => (q*(A*(q^n/(1-q))))*‖t‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hGeom A).const_mul q).mul_const ‖t‖
  have hz : ‖W-P t‖ ≤ 0 := le_of_tendsto_of_tendsto hlim hb (Filter.Eventually.of_forall hErrStep)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

end

end SqrtDiffusion.Predictor.NovemberCausal
