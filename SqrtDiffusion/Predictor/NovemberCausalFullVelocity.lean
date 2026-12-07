import SqrtDiffusion.Predictor.NovemberCausalBootstrap

/-! A successful actual paid tape controls the entire computed predictor,
including its glued velocity on the full horizon. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

section Normed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Upgrade the actual causal position bootstrap to pointwise glued
velocity on the full open-left time interval. Time zero is handled by its
separate callback rather than by a spurious derivative of the glued path. -/
theorem causal_full_accuracy_from_neighborhood
    {H : ℝ} (hH : 0 < H) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache trueCache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity centered : ℝ → E) (posterior : ℝ → E → E)
    {L A v ε D radius : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hD : 0 ≤ D) (hR : 0 ≤ radius) (hshort : 21*L*H ≤ 1/2)
    (hbudget : 42*(elapsedTime H m J m*A+H*(v+D+ε+D)) ≤ radius)
    (hExact : ∀ x ∈ Icc 0 H,
      IntervalIntegrable exactVelocity volume 0 x ∧
      (∫ u in 0..x, exactVelocity u) = exactPoint x-z)
    (hCenter : ∀ u, exactVelocity u = Real.exp u • trueCache + centered u)
    (hCenter0 : centered 0 = 0)
    (hCache : ∀ u ∈ Icc 0 H, ‖Real.exp u • (cache-trueCache)‖ ≤ D)
    (hStartup : ∀ u ∈ Ioc 0 (elapsedTime H m J m),
      ‖Real.exp u • cache-exactVelocity u‖ ≤ A)
    (hOracle : let M := squareMesh H m J r hm hr
      ∀ k, 0 < k → k < (J+1)*m →
        let x := position M z cache oracle k
        ‖oracle k x-posterior (M.time k) x‖ ≤ v)
    (hNeighborhood : ∀ u ∈ Icc 0 H, ∀ x,
      ‖x-exactPoint u‖ ≤ radius →
      ‖posterior u x-exactVelocity u‖ ≤ L*‖x-exactPoint u‖)
    (hFit : ∀ i < (J+1)*m, m ≤ i →
      ∃ c : Fin (r+1) → E, ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
        ‖centered (elapsedTime H m J i +
          (elapsedTime H m J (i+1)-elapsedTime H m J i)*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval c θ‖ ≤ ε) :
    let M := squareMesh H m J r hm hr
    let W := squareWeights H m J r hm hr
    let N := (J+1)*m
    (∀ u ∈ Icc 0 H, ‖glue M.time (causalPoint M W z cache oracle) z N u-exactPoint u‖ ≤ radius) ∧
    (∀ u ∈ Ioc 0 H,
      ‖glue M.time (causalVelocity M W z cache oracle) 0 N u-exactVelocity u‖ ≤
        max A (21*(L*radius+v+D+ε+D))) := by
  let M := squareMesh H m J r hm hr
  let W := squareWeights H m J r hm hr
  let N := (J+1)*m
  have h0 : M.time 0 = 0 := elapsedTime_zero H m J
  have hN : M.time N = H := elapsedTime_terminal H J hm
  have hNE : elapsedTime H m J N = H := hN
  have hs : ∀ i, M.time i < M.time (i+1) := elapsedTime_lt_succ hH hm J
  have hmono := (strictMono_nat_of_lt_succ hs).monotone
  obtain ⟨hNodes,hPos⟩ := causal_prefix_from_neighborhood hH hm hr z cache trueCache oracle
    exactPoint exactVelocity centered posterior N le_rfl hL hA hv hε hD hR hshort hbudget
    (by simpa only [hNE] using hExact) hCenter hCenter0 hCache hStartup hOracle
    (by simpa only [hNE] using hNeighborhood) hFit
  change (∀ u ∈ Icc 0 H, ‖glue M.time (causalPoint M W z cache oracle) z N u-exactPoint u‖ ≤ radius) ∧ _
  rw [hN] at hPos
  refine ⟨hPos,?_⟩
  intro u hu
  have hu' : u ∈ Ioc (M.time 0) (M.time N) := by simpa only [h0,hN] using hu
  obtain ⟨i,hi,hiu⟩ := exists_cell_of_mem M.time hu'
  rw [glue_eq_cell_of_mem M.time _ _ hmono hi hiu]
  change ‖causalVelocity M W z cache oracle i u-exactVelocity u‖ ≤ _
  by_cases him : i < m
  · have hinit : i < M.startup := him
    rw [causalVelocity, ite_eq_left hinit]
    exact (hStartup u ⟨hu.1,hiu.2.trans (hmono (Nat.succ_le_of_lt him))⟩).trans (le_max_left _ _)
  · have hmi := le_of_not_gt him
    obtain ⟨c,hc⟩ := hFit i hi hmi
    have hd := sub_pos.mpr (hs i)
    have hθ0 : 0 ≤ (u-M.time i)/(M.time (i+1)-M.time i) :=
      div_nonneg (sub_nonneg.mpr hiu.1.le) hd.le
    have hθ1 : (u-M.time i)/(M.time (i+1)-M.time i) ≤ 1 := by
      apply (div_le_iff₀ hd).mpr
      simpa only [one_mul] using sub_le_sub_right hiu.2 (M.time i)
    have hData (j : Fin (r+1)) :
        ‖datum M cache oracle (history M z cache oracle i) (M.stencil i j) -
          centered (M.time (M.stencil i j))‖ ≤ L*radius+(v+D) := by
      let k := M.stencil i j
      have hki : k ≤ i := M.prior i j
      have hkN := hki.trans_lt hi
      change ‖datum M cache oracle (history M z cache oracle i) k-centered (M.time k)‖ ≤ _
      by_cases hk : k = 0
      · rw [hk, datum, ite_eq_left rfl, h0, hCenter0, sub_zero, norm_zero]
        positivity
      · have hk0 := Nat.pos_of_ne_zero hk
        let x := position M z cache oracle k
        let t := M.time k
        have ht : t ∈ Icc 0 H := ⟨h0 ▸ hmono (Nat.zero_le k),
          (hmono hkN.le).trans_eq hN⟩
        have hDist := hNodes k hkN.le
        have hO := hOracle k hk0 hkN
        have hP := (hNeighborhood t ht x hDist).trans (mul_le_mul_of_nonneg_left hDist hL)
        have hK := hCache t ht
        have he : datum M cache oracle (history M z cache oracle i) k-centered t =
            (oracle k x-posterior t x)+(posterior t x-exactVelocity t) -
              Real.exp t • (cache-trueCache) := by
          rw [datum, ite_eq_right hk, history_eq_position M z cache oracle hki, hCenter, smul_sub]
          dsimp [x,t]
          abel
        rw [show M.time k = t from rfl, he]
        have hsum := (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hO hP)) hK)
        linarith
    have hData0 : 0 ≤ L*radius+(v+D) := by positivity
    have hl := square_cell_velocity_error H hm hr z cache oracle centered hmi hData0
      (ne_of_gt (hs i)) hθ0 hθ1 c hc hData
    have hsplit : causalVelocity M W z cache oracle i u-exactVelocity u =
        (cellVelocity M W cache oracle z i u-(Real.exp u • cache+centered u)) +
          Real.exp u • (cache-trueCache) := by
      have hnot : ¬i < M.startup := him
      rw [hCenter u,causalVelocity,ite_eq_right hnot,smul_sub]
      abel
    rw [hsplit]
    have hb := (norm_add_le _ _).trans (add_le_add hl (hCache u ⟨hu.1.le,hu.2⟩))
    refine le_trans ?_ (le_max_right _ _)
    linarith

end Normed
end SqrtDiffusion.Predictor.NovemberCausal
