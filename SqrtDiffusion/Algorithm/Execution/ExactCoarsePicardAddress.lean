import SqrtDiffusion.Algorithm.Execution.ExactFinePicardAddress
import SqrtDiffusion.Algorithm.Execution.ExactCoarseEulerAddress

/-! # Every reached source coarse-address row, including the last rejected round -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0≤x) (hx1 : x≤p.hC)
variable (Cstar : ℝ) (a : ExactCoarsePrefixAddress p x hx0 hx1)
variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → Posterior.HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))

omit [MeasurableSpace H] in
theorem exactCoarsePicardAddress_row_length (k : ℕ) (w : H)
    (hk : coarsePicardReach k (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)) :
    (coarsePicardRow k (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)).length = p.common.J^2 :=
  coarsePicardRow_length p.common.two_le_J _ _ Cstar _ _ _ (exactVarianceScore prior) z g0 g1 gs k w hk

omit [MeasurableSpace H] in
theorem exactCoarsePicardAddress_raw_slot (k : ℕ) (w : H)
    (hk : coarsePicardReach k (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w))
    (i j : Fin p.common.J) :
    ((exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w).2.2)[2+2*p.common.J+k*coarseRoundAllowance p.common.J+i.val*p.common.J+j.val]? =
      some (scoreEvent (exactVarianceScore prior) (coarseNodeQuery p.common.two_le_J
        (exactCoarsePrefixCell p x hx0 hx1 a).left (exactCoarsePrefixCell p x hx0 hx1 a).length (z w)
        (Oracle.normalizedField (exactVarianceScore prior) (exactCoarsePrefixCell p x hx0 hx1 a).left (z w))
        (coarseStoredRecurrence p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
          (exactCoarsePrefixCell p x hx0 hx1 a).length (z w)
          (Oracle.normalizedField (exactVarianceScore prior) (exactCoarsePrefixCell p x hx0 hx1 a).left (z w))
          (exactVarianceScore prior) k) i j)) :=
  coarsePicardRow_raw_slot p.common.two_le_J _ _ Cstar _ _ _ (exactVarianceScore prior) z g0 g1 gs k w hk i j

omit [MeasurableSpace H] in
theorem exactCoarsePicardAddress_point (k : ℕ) (w : H)
    (hk : coarsePicardReach k (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w))
    (i j : Fin p.common.J) :
    (coarsePicardRawEvent k i j (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)).1.point =
      canonicalCoarsePicard prior p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
        (exactCoarsePrefixCell p x hx0 hx1 a).length k
        (coarseNode p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
          (exactCoarsePrefixCell p x hx0 hx1 a).length i j) (z w) :=
  coarsePicardRawEvent_point prior p.common.two_le_J _ _ Cstar _ _ _ z g0 g1 gs k w hk i j

theorem exactCoarsePicardAddress_point_map (μ : Measure H) (hp : MemLp id 2 prior)
    (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs)
    (k : ℕ) (i j : Fin p.common.J) {R : Set H} (hR : MeasurableSet R)
    (hsupp : ∀ w ∈ R, coarsePicardReach k (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)) :
    ((μ.restrict R).map (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs)).map
        (fun r => (coarsePicardRawEvent k i j r).1.point) =
      ((μ.restrict R).map z).map (canonicalCoarsePicard prior p.common.two_le_J
        (exactCoarsePrefixCell p x hx0 hx1 a).left (exactCoarsePrefixCell p x hx0 hx1 a).length k
        (coarseNode p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
          (exactCoarsePrefixCell p x hx0 hx1 a).length i j)) :=
  coarsePicard_history_point_map prior p.common.two_le_J _ _ Cstar _ _ _ z g0 g1 gs μ hz h0 h1 hg hp k i j hR hsupp

omit [MeasurableSpace H] in
theorem exactCoarsePicardAddress_query_domain (k : ℕ) (w : H)
    (hk : coarsePicardReach k (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w))
    (i j : Fin p.common.J) :
    let e := coarsePicardRawEvent k i j (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)
    e.1.time ∈ Set.Icc p.common.uMin p.common.uMax ∧ e.1.variance ∈ Set.Icc data.delta p.common.T := by
  have hs := exactCoarsePicardAddress_raw_slot p x hx0 hx1 Cstar a prior z g0 g1 gs k w hk i j
  have he : coarsePicardRawEvent k i j (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w) = _ :=
    coarsePicardRawEvent_actual p.common.two_le_J _ _ Cstar _ _ _ (exactVarianceScore prior) z g0 g1 gs k w hk i j
  dsimp only
  rw [he]
  exact exactCoarseEulerAddress_query_domain p x hx0 hx1 Cstar a prior z g0 g1 gs w _ (List.mem_of_getElem? hs)

end SqrtDiffusion.Algorithm.Execution
