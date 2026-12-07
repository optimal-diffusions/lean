import SqrtDiffusion.Predictor.NovemberCausalNodalStability

/-! A local posterior Lipschitz estimate is invoked only after the earlier
computed node has been proved to be in the regular neighborhood. -/

open Set MeasureTheory
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The manuscript's causal bootstrap, including the next node before its
draw. No global or a priori computed-path covariance bound is assumed. -/
theorem causal_prefix_from_neighborhood
    {H : ℝ} (hH : 0 < H) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache trueCache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity centered : ℝ → E) (posterior : ℝ → E → E)
    (N : ℕ) (hN : N ≤ (J+1)*m) {L A v ε D radius : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hD : 0 ≤ D) (hR : 0 ≤ radius) (hshort : 21*L*H ≤ 1/2)
    (hbudget : 42*(elapsedTime H m J m*A+H*(v+D+ε+D)) ≤ radius)
    (hExact : ∀ x ∈ Icc 0 (elapsedTime H m J N),
      IntervalIntegrable exactVelocity volume 0 x ∧
      (∫ u in 0..x, exactVelocity u) = exactPoint x-z)
    (hCenter : ∀ u, exactVelocity u = Real.exp u • trueCache + centered u)
    (hCenter0 : centered 0 = 0)
    (hCache : ∀ u ∈ Icc 0 H, ‖Real.exp u • (cache-trueCache)‖ ≤ D)
    (hStartup : ∀ u ∈ Ioc 0 (elapsedTime H m J m),
      ‖Real.exp u • cache-exactVelocity u‖ ≤ A)
    (hOracle : let M := squareMesh H m J r hm hr
      ∀ k, 0 < k → k < N →
        let x := position M z cache oracle k
        ‖oracle k x-posterior (M.time k) x‖ ≤ v)
    (hNeighborhood : ∀ u ∈ Icc 0 (elapsedTime H m J N), ∀ x,
      ‖x-exactPoint u‖ ≤ radius →
      ‖posterior u x-exactVelocity u‖ ≤ L*‖x-exactPoint u‖)
    (hFit : ∀ i < N, m ≤ i →
      ∃ c : Fin (r+1) → E, ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
        ‖centered (elapsedTime H m J i +
          (elapsedTime H m J (i+1)-elapsedTime H m J i)*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval c θ‖ ≤ ε) :
    let M := squareMesh H m J r hm hr
    let W := squareWeights H m J r hm hr
    (∀ k ≤ N, ‖position M z cache oracle k-exactPoint (M.time k)‖ ≤ radius) ∧
      ∀ u ∈ Icc 0 (M.time N),
        ‖glue M.time (causalPoint M W z cache oracle) z N u-exactPoint u‖ ≤ radius := by
  let M := squareMesh H m J r hm hr
  let W := squareWeights H m J r hm hr
  have htime0 : M.time 0 = 0 := elapsedTime_zero H m J
  have hstep : ∀ k, M.time k < M.time (k+1) := elapsedTime_lt_succ hH hm J
  have hmono := (strictMono_nat_of_lt_succ hstep).monotone
  have hposTime (k : ℕ) : 0 ≤ M.time k := htime0 ▸ hmono (Nat.zero_le k)
  have hmaxTime (k : ℕ) (hk : k ≤ N) : M.time k ≤ H :=
    (hmono (hk.trans hN)).trans_eq (elapsedTime_terminal H J hm)
  have hb (k : ℕ) (hk : k ≤ N)
      (hp : ∀ j < k, 0 < j → ‖position M z cache oracle j-exactPoint (M.time j)‖ ≤ radius) :
      ∀ u ∈ Icc 0 (M.time k),
        ‖glue M.time (causalPoint M W z cache oracle) z k u-exactPoint u‖ ≤ radius := by
    have hs := causal_prefix_of_nodal_errors hH hm hr z cache trueCache oracle
      exactPoint exactVelocity centered posterior k (hk.trans hN) hL hA hv hε hD hshort
      (fun u hu => hExact u ⟨hu.1,hu.2.trans (hmono hk)⟩)
      hCenter hCenter0 hCache hStartup
      (fun j hj0 hjk => hOracle j hj0 (hjk.trans_le hk))
      (fun j hj0 hjk => hNeighborhood (M.time j)
        ⟨hposTime j, hmono (hjk.le.trans hk)⟩ _ (hp j hjk hj0))
      (fun i hik hi => hFit i (hik.trans_le hk) hi)
    intro u hu
    apply (hs u hu).trans
    apply le_trans ?_ hbudget
    gcongr
    · exact min_le_right _ _
    · exact hmaxTime k hk
  have hnodes (k : ℕ) : k ≤ N →
      ‖position M z cache oracle k-exactPoint (M.time k)‖ ≤ radius := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst k
        have hz := (hExact 0 ⟨le_rfl,hposTime N⟩).2
        rw [intervalIntegral.integral_same] at hz
        have hz0 : exactPoint 0 = z := sub_eq_zero.mp hz.symm
        simpa [htime0, hz0] using hR
      · have hkpos := Nat.pos_of_ne_zero hk0
        have hq := hb k hk (fun j hj _ => ih j hj (hj.le.trans hk))
          (M.time k) ⟨hposTime k, le_rfl⟩
        rw [causal_node_error M W z cache oracle k hkpos le_rfl hstep] at hq
        exact hq
  exact ⟨hnodes, hb N le_rfl (fun j hj _ => hnodes j hj.le)⟩

end SqrtDiffusion.Predictor.NovemberCausal
