import DiffusionLower.Revision20261203.PreprocessingLinearScore

/-! The exact-score affine oracle uses one row for the density and one
for each physical gradient numerator coordinate, chosen measurably
from the actual adaptive query. -/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {d M : ℕ}

def scorePacketEntry (x : ℝ × Euc d) : Option (Fin d) → ℝ
  | none => x.1
  | some j => x.2 j

private theorem scorePacketEntry_continuous (i : Option (Fin d)) :
    Continuous (fun x : ℝ × Euc d => scorePacketEntry x i) := by cases i <;> unfold scorePacketEntry <;> fun_prop

def signedPairScoreRow (zPlus zMinus : Fin M → Euc d) (B : ℝ) (q : Query d)
    (i : Option (Fin d)) : Euc M :=
  WithLp.toLp 2 (fun j => scorePacketEntry (affineScoreCoeff zPlus zMinus B q.1 q.2 j) i)

private theorem affineScoreFeature_measurable (y : Euc d) :
    Measurable (fun q : Query d => affineScoreFeature q.1 q.2 y) := by
  unfold affineScoreFeature gaussianKernel
  fun_prop

theorem signedPairScoreRow_measurable (zPlus zMinus : Fin M → Euc d) (B : ℝ)
    (i : Option (Fin d)) :
    Measurable (fun q : Query d => signedPairScoreRow zPlus zMinus B q i) := by
  unfold signedPairScoreRow
  apply (WithLp.measurable_toLp 2 (Fin M → ℝ)).comp
  apply Measurable.of_eval
  intro j
  exact (scorePacketEntry_continuous i).measurable.comp
    ((measurable_const (a:=((2*M*B:ℝ)⁻¹))).smul ((affineScoreFeature_measurable (zPlus j)).sub
      (affineScoreFeature_measurable (zMinus j))))

def signedPairScorePostprocess (zPlus zMinus : Fin M → Euc d) (q : Query d)
    (y : Option (Fin d) → ℝ) : Euc d :=
  let c := affineScoreBase zPlus zMinus q.1 q.2
  (q.1*(c.1+y none))⁻¹ • (c.2+WithLp.toLp 2 (fun i => y (some i)))

theorem signedPairScorePostprocess_measurable (zPlus zMinus : Fin M → Euc d) :
    Measurable (fun p : Query d × (Option (Fin d) → ℝ) => signedPairScorePostprocess zPlus zMinus p.1 p.2) := by
  let c := fun q : Query d => affineScoreBase zPlus zMinus q.1 q.2
  have hc : Measurable c := by
    apply Finset.measurable_sum
    intro j hj
    exact (measurable_const (a:=((2*M:ℝ)⁻¹))).smul ((affineScoreFeature_measurable (zPlus j)).add
      (affineScoreFeature_measurable (zMinus j)))
  let a := fun p : Query d × (Option (Fin d) → ℝ) => c p.1
  have ha : Measurable a := hc.comp measurable_fst
  have hy (i : Option (Fin d)) : Measurable (fun p : Query d × (Option (Fin d) → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hv : Measurable (fun p : Query d × (Option (Fin d) → ℝ) =>
      WithLp.toLp 2 (fun i : Fin d => p.2 (some i))) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval (fun i => hy (some i)))
  exact ((measurable_fst.comp measurable_fst).mul ((measurable_fst.comp ha).add (hy none))).inv.smul
    ((measurable_snd.comp ha).add hv)

/-- The formal row program returns the literal exact convolution score
at every positive query time on the legal latent cube. -/
theorem signedPairScoreRows_exact (hM : 0 < M) (zPlus zMinus : Fin M → Euc d)
    {B : ℝ} (hB : 0 < B) (q : Query d) (hq : 0 < q.1)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) :
    signedPairScorePostprocess zPlus zMinus q
      (fun i => ⟪signedPairScoreRow zPlus zMinus B q i,u⟫) =
        exactScore (signedPairPrior zPlus zMinus B u.ofLp) q.1 q.2 := by
  let w := fun j : Fin M => affineScoreCoeff zPlus zMinus B q.1 q.2 j
  let c := affineScoreBase zPlus zMinus q.1 q.2
  let a := c+∑ j, u j • w j
  have h := (signedPair_exact_score_explicit_measurements hM zPlus zMinus hB hq q.2 u.ofLp hu).2.2
  change exactScore _ q.1 q.2 = (q.1*a.1)⁻¹ • a.2 at h
  rw [h]
  have hRow (i : Option (Fin d)) : ⟪signedPairScoreRow zPlus zMinus B q i,u⟫ =
      ∑ j, u j*scorePacketEntry (w j) i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Real.inner_apply]
    exact mul_comm _ _
  simp_rw [hRow]
  unfold signedPairScorePostprocess
  change (q.1*(c.1+∑ j, u j*(w j).1))⁻¹ •
    (c.2+WithLp.toLp 2 (fun i : Fin d => ∑ j, u j*(w j).2 i)) = (q.1*a.1)⁻¹ • a.2
  have h1 : a.1=c.1+∑ j, u j*(w j).1 := by simp [a,Prod.fst_sum,smul_eq_mul]
  have h2 : a.2=c.2+WithLp.toLp 2 (fun i : Fin d => ∑ j, u j*(w j).2 i) := by
    apply WithLp.ofLp_injective
    funext i
    simp [a,Prod.snd_sum,WithLp.ofLp_sum,WithLp.ofLp_smul,smul_eq_mul]
  rw [h1,h2]

end
end DiffusionLower.Revision20261203
