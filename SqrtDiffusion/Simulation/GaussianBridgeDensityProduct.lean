import SqrtDiffusion.Simulation.GaussianBridgeDensity

/-!
# The bridge density as an explicit finite heat-kernel product

These equalities hold for every finite input array, including the empty array.
Their algebraic content does not require positivity or ordering assumptions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion.Simulation

/-- Complete an arbitrary interior point array with its given endpoints. -/
def bridgeCompletePoints {E : Type*} (n : ℕ) (x y : E) (z : Fin n → E) :
    Fin (n+2) → E := Fin.cons x (Fin.snoc z y)

lemma bridgeCompletePoints_tail {E : Type*} (n : ℕ) (x y : E)
    (z : Fin (n+1) → E) (k : Fin (n+2)) :
    bridgeCompletePoints (n+1) x y z k.succ =
      bridgeCompletePoints n (z 0) y (Fin.tail z) k := by
  simp only [bridgeCompletePoints, Fin.cons_succ, Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]

lemma bridgeChainDensity_eq_prod (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) (z : BridgePoints d n) :
    bridgeChainDensity d n h x y t z =
      ∏ k : Fin (n+1),
        heatDensity d (bridgeGrid n h t k.succ - bridgeGrid n h t k.castSucc)
          (bridgeCompletePoints n x y z k.succ - bridgeCompletePoints n x y z k.castSucc) := by
  induction n generalizing h x y with
  | zero => simp [bridgeChainDensity, bridgeGrid, bridgeCompletePoints, Fin.snoc]
  | succ n ih =>
    rw [bridgeChainDensity, Fin.prod_univ_succ, ih]
    congr 1
    · simp [bridgeGrid, bridgeCompletePoints]
    · apply Finset.prod_congr rfl
      intro k _
      simp only [← Fin.succ_castSucc, bridgeGrid_tail, bridgeCompletePoints_tail,
        add_sub_add_left_eq_sub]

lemma bridgeDensity_eq_prod_div (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) (z : BridgePoints d n) :
    bridgeDensity d n h x y t z =
      (∏ k : Fin (n+1),
        heatDensity d (bridgeGrid n h t k.succ - bridgeGrid n h t k.castSucc)
          (bridgeCompletePoints n x y z k.succ - bridgeCompletePoints n x y z k.castSucc)) /
        heatDensity d h (y-x) := by
  rw [bridgeDensity, bridgeChainDensity_eq_prod]

/-- Every complete-grid gap is positive on the source domain. -/
lemma bridgeGrid_gap_pos (n : ℕ) {h : ℝ} (hh : 0 < h)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) (k : Fin (n+1)) :
    0 < bridgeGrid n h t k.succ - bridgeGrid n h t k.castSucc := by
  induction n generalizing h with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [bridgeGrid, Fin.snoc] using hh
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [bridgeGrid] using (ht.2 0).1
    · simp only [← Fin.succ_castSucc, bridgeGrid_tail, add_sub_add_left_eq_sub]
      exact ih (sub_pos.mpr (ht.2 0).2) (orderedTimes_shift_tail ht) i

/-- Exact finite heat-chain product law for the implemented scalar-normal sampler. -/
theorem gaussianBridge_density_prod (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    (bridgeNormalLaw d n).map (gaussianBridge d n h x y fallback t) =
      (volume : Measure (BridgePoints d n)).withDensity
        (fun z => ENNReal.ofReal
          ((∏ k : Fin (n+1),
            heatDensity d (bridgeGrid n h t k.succ - bridgeGrid n h t k.castSucc)
              (bridgeCompletePoints n x y z k.succ - bridgeCompletePoints n x y z k.castSucc)) /
            heatDensity d h (y-x))) := by
  simpa only [bridgeDensity_eq_prod_div] using gaussianBridge_density d n hh x y fallback ht

@[simp] lemma heatDensity_dim_zero (r : ℝ) (z : EuclideanSpace ℝ (Fin 0)) :
    heatDensity 0 r z = 1 := by
  have hz : z = 0 := Subsingleton.elim _ _
  subst z
  simp [heatDensity, Oracle.affineGaussianDensity, Channel.gaussianConstant]

@[simp] lemma bridgeChainDensity_dim_zero (n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin 0)) (t : Fin n → ℝ) (z : BridgePoints 0 n) :
    bridgeChainDensity 0 n h x y t z = 1 := by
  rw [bridgeChainDensity_eq_prod]
  simp only [heatDensity_dim_zero, Finset.prod_const_one]

@[simp] lemma bridgeDensity_dim_zero (n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin 0)) (t : Fin n → ℝ) (z : BridgePoints 0 n) :
    bridgeDensity 0 n h x y t z = 1 := by
  simp [bridgeDensity]

end SqrtDiffusion.Simulation
