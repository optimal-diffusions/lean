import SqrtDiffusion.Algorithm.ForestFrontier
import SqrtDiffusion.Algorithm.ForestLayers

/-! # Direct exact-schedule bounded stopping forest

This specializes the constructed geometric forest to the actual exact schedule,
its original shift, its squared fine scale, and margin three. It does not
instantiate a local numerical procedure or an adaptive stochastic execution.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm
variable {c : Parameters.Constants} {data : Parameters.ProblemData}

abbrev ExactRejectionChoice (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) := (exactGrid s x hx0 hx1).RejectionChoice s.hF 3

abbrev ExactPotentialAddress (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) := (exactGrid s x hx0 hx1).PotentialAddress s.hF 3

def exactStoppingForest (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (bits : ExactRejectionChoice s x hx0 hx1) :=
  (exactGrid s x hx0 hx1).stoppingForest s.hF_pos bits

def exactForestNodes (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (bits : ExactRejectionChoice s x hx0 hx1) :=
  (exactGrid s x hx0 hx1).forestNodes s.hF_pos bits

def exactForestLeaves (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (bits : ExactRejectionChoice s x hx0 hx1) :=
  (exactGrid s x hx0 hx1).forestLeaves s.hF_pos bits

def exactForestSplits (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (bits : ExactRejectionChoice s x hx0 hx1) :=
  (exactGrid s x hx0 hx1).forestSplits s.hF_pos bits

def exactLeafPartition (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) (bits : ExactRejectionChoice s x hx0 hx1) :=
  (exactForestLeaves s x hx0 hx1 bits).map (exactGrid s x hx0 hx1).intervalView

section Exact
variable (s : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC)
variable (bits : ExactRejectionChoice s x hx0 hx1)

theorem exactForestLeaves_chain :
    IntervalChain s.common.uMin (exactLeafPartition s x hx0 hx1 bits) s.common.uMax :=
  (exactGrid s x hx0 hx1).forestLeaves_chain s.hF_pos (by decide) bits

theorem exactLeafPartition_nonempty : exactLeafPartition s x hx0 hx1 bits ≠ [] :=
  (exactForestLeaves_chain s x hx0 hx1 bits).nonempty_of_lt s.common.uMin_lt_uMax

theorem exactForestNodes_nodup : (exactForestNodes s x hx0 hx1 bits).Nodup :=
  (exactGrid s x hx0 hx1).forestNodes_nodup s.hF_pos (by decide) bits

theorem exactForest_count_identities :
    (exactForestLeaves s x hx0 hx1 bits).length =
      (exactInitialPartition s x hx0 hx1).length + (exactForestSplits s x hx0 hx1 bits).length ∧
    (exactForestNodes s x hx0 hx1 bits).length =
      (exactInitialPartition s x hx0 hx1).length + 2 * (exactForestSplits s x hx0 hx1 bits).length :=
  ⟨(exactGrid s x hx0 hx1).forestLeaves_length s.hF_pos (by decide) bits,
    (exactGrid s x hx0 hx1).forestNodes_length s.hF_pos (by decide) bits⟩

theorem exactForest_count_bounds :
    (exactForestSplits s x hx0 hx1 bits).length ≤ (exactGrid s x hx0 hx1).rootCount 3 *
      (2 ^ (exactGrid s x hx0 hx1).fineDepth s.hF - 1) ∧
    (exactForestLeaves s x hx0 hx1 bits).length ≤ (exactGrid s x hx0 hx1).boundaryCount s.hF 3 +
      (exactGrid s x hx0 hx1).rootCount 3 * 2 ^ (exactGrid s x hx0 hx1).fineDepth s.hF ∧
    (exactForestNodes s x hx0 hx1 bits).length ≤ Fintype.card (ExactPotentialAddress s x hx0 hx1) :=
  ⟨(exactGrid s x hx0 hx1).forestSplits_le s.hF_pos (by decide) bits,
    (exactGrid s x hx0 hx1).forestLeaves_le s.hF_pos (by decide) bits,
    (exactGrid s x hx0 hx1).forestNodes_le s.hF_pos (by decide) bits⟩

theorem exactPotential_count_lt :
    (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      4 * (s.common.uMax - s.common.uMin + s.hC) / s.hF + 2 := by
  have h := (exactGrid s x hx0 hx1).potential_count_lt s.hF_pos s.hF_lt_hC.le (by decide : 1 ≤ 3)
  convert h using 1
  dsimp [exactGrid]
  norm_num
  ring

theorem exactPotential_count_bounds :
    (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      4 * (s.common.uMax - s.common.uMin + s.hC) / s.hF + 2 ∧
    4 * (s.common.uMax - s.common.uMin + s.hC) / s.hF + 2 <
      4 * (s.common.uMax - s.common.uMin + 1) / s.hF + 2 := by
  refine ⟨exactPotential_count_lt s x hx0 hx1, ?_⟩
  have h := div_lt_div_of_pos_right (show 4 * (s.common.uMax - s.common.uMin + s.hC) <
    4 * (s.common.uMax - s.common.uMin + 1) by linarith [s.hC_lt_one]) s.hF_pos
  linarith

theorem exactLeafPartition_closed_cover (t : ℝ) :
    (∃ v ∈ exactLeafPartition s x hx0 hx1 bits, t ∈ v.closed) ↔
      t ∈ Icc s.common.uMin s.common.uMax :=
  (exactForestLeaves_chain s x hx0 hx1 bits).closed_cover
    (exactLeafPartition_nonempty s x hx0 hx1 bits) t

theorem exactLeafPartition_halfOpen_unique {t : ℝ} (ht : t ∈ Ico s.common.uMin s.common.uMax) :
    ∃! z, z ∈ exactForestLeaves s x hx0 hx1 bits ∧
      t ∈ ((exactGrid s x hx0 hx1).intervalView z).halfOpen :=
  (exactGrid s x hx0 hx1).forestLeaves_halfOpen_unique s.hF_pos (by decide) bits ht

theorem exactLeafPartition_interiors_disjoint {v w : InitialCell}
    (hv : v ∈ exactLeafPartition s x hx0 hx1 bits) (hw : w ∈ exactLeafPartition s x hx0 hx1 bits)
    (hne : v ≠ w) : Disjoint v.interior w.interior :=
  (exactForestLeaves_chain s x hx0 hx1 bits).interiors_disjoint hv hw hne

theorem exactForest_all_false :
    exactLeafPartition s x hx0 hx1 (fun _ => false) = exactInitialPartition s x hx0 hx1 :=
  (exactGrid s x hx0 hx1).forestLeaves_all_false s.hF_pos 3

theorem exactForest_all_true_complete (z : ExactPotentialAddress s x hx0 hx1) :
    z ∈ exactForestNodes s x hx0 hx1 (fun _ => true) :=
  (exactGrid s x hx0 hx1).forestNodes_all_true_complete s.hF_pos (by decide) z

theorem exactForest_unvisited_invariance (other : ExactRejectionChoice s x hx0 hx1)
    (h : ∀ a, (exactGrid s x hx0 hx1).coarseInclusion a ∈ exactForestNodes s x hx0 hx1 bits →
      bits a = other a) : exactStoppingForest s x hx0 hx1 bits = exactStoppingForest s x hx0 hx1 other :=
  (exactGrid s x hx0 hx1).stoppingForest_congr_visited s.hF_pos (by decide) bits other h

/-- The T4-facing lookahead holds even for unvisited potential root descendants. -/
theorem exactPotential_root_lookahead (z : (exactGrid s x hx0 hx1).RootAddress s.hF 3) :
    (exactGrid s x hx0 hx1).descendantStart ((exactGrid s x hx0 hx1).rootIndex z.1) z.2.1.val z.2.2.val +
      3 * (exactGrid s x hx0 hx1).mesh z.2.1.val ≤ s.common.uMax :=
  (exactGrid s x hx0 hx1).exact_descendant_lookahead
    ((exactGrid s x hx0 hx1).rootIndex_isRoot z.1) _ _ z.2.2.isLt

theorem exactPotential_boundary_bounds (j : Fin ((exactGrid s x hx0 hx1).boundaryCount s.hF 3)) :
    let v := (exactGrid s x hx0 hx1).intervalView (f := s.hF) (m := 3) (.inl j)
    s.common.uMin ≤ v.left ∧ v.right ≤ s.common.uMax ∧ 0 < v.length ∧ v.length ≤ s.hF := by
  have hb := (exactGrid s x hx0 hx1).intervalView_bounds s.hF_pos (by decide : 1 ≤ 3) (.inl j)
  have hl := (exactGrid s x hx0 hx1).boundaryCells_fine s.hF_pos (by decide : 1 ≤ 3) (List.get_mem _ j)
  exact ⟨hb.1, hb.2.2, hl⟩

end Exact
end SqrtDiffusion.Algorithm
