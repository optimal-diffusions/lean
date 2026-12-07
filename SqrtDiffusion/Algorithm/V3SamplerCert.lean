import SqrtDiffusion.Algorithm.V3SamplerInst
import SqrtDiffusion.Algorithm.V3ComparisonExceptions
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSourceCompleteness

/-! # Claim B for the concrete sampler: accepted tests certify the local step

`docs/implementation/V3-sampler.md`; `top_down_proof.tex`, Claim `claim:sound`.  `CoarseCert` is the conjunction of the starting
moment bound (P1, outside the localization exception) and the certificates of `prop:predictor-certificate`(i) for an accepted
coarse step (P2, P3: `predictor_certificate_approx_firstExc`); `BoundaryCert` is the certificate of `lem:boundary-step`
(`boundary_step_approx`).  `coarseCert_of_not_ex` and `boundaryCert_of_not_ex` are Claim B: outside the per-step exception an
accepted coarse step, resp. every boundary step, is certified.  `CertRec` is the set `Cert` of the claims.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Posterior
  SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
  SqrtDiffusion.Predictor SqrtDiffusion.DirRes SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution

variable {S : DirApproxSchedData}

/-- **P1 and the certificates `eq:predictor-bounds` of an accepted coarse step** on `[s, s + h]` from the starting point `q.1`
with seeds `q.2`: the starting posterior moment bound, the cache error `≤ E_c`, the posterior moment and covariance bounds along
the candidate, and the residual bound of the candidate on every panel. -/
def CoarseCert (S : DirApproxSchedData) (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)
    (h s : ℝ) (q : Pt S × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)) : Prop :=
  PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) ∧
  ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h ∧
  (∀ u ∈ Icc s (s + h),
    PosteriorExpMoment prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
      (dirApproxV3KLToSeeds q.2) (schedParams S h).K u) (dirKLPredTheta / 90)
      (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev (schedParams S h)
      (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2) (schedParams S h).K u))) ≤
      632 * (12 * S.tol h)) ∧
  (∀ i : Fin (NN S + 1), ∀ t ∈ directCoarsePanel (NN S + 1) s h i, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
    HasDerivWithinAt (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
      (dirApproxV3KLToSeeds q.2) (schedParams S h).K) d (directCoarsePanel (NN S + 1) s h i) t →
    ‖d - Channel.posteriorMean prior t (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
      (dirApproxV3KLToSeeds q.2) (schedParams S h).K t)‖ ≤ S.eps h)

/-- **The boundary certificate** (`lem:boundary-step`): the guiding premises of the Euler predictor with the cached estimate
of error at most `E_b`. -/
def BoundaryCert (S : DirApproxSchedData) (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)
    (s h : ℝ) (z : Pt S) : Prop :=
  DirApproxV3BndConsumer.BoundaryCertificateAt S prior score s h z ∧
    ∀ u ∈ Icc s (s + h),
      ‖returnedVelocity S.sched.common.two_le_J score s h z u -
        Channel.posteriorMean prior u (returnedCurve S.sched.common.two_le_J score s h z u)‖ ≤
        3 * S.bndE + S.L1 * h * (S.d1 * Real.sqrt S.d1)

theorem uMax_Gr (S : DirApproxSchedData) : (Gr S).uMax = -Real.log S.data.delta / 2 := by
  change -(1 / 2) * Real.log S.data.delta = _
  ring

section ClaimB

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)

/-- **Claim B, coarse steps**: outside the per-step source exception `dirKLSourceException` (replica tolerance `c_rep = KLSchedGuards.dirKLRepConst`;
this is `coarseEx`) an accepted candidate is certified. -/
theorem coarseCert_of_not_ex (L : ApproxLayer S prior score (Gr S).uMax εsc) {p : Σ _ : ℕ, ℕ}
    (hp : p ∈ (Gr S).coarse) (z : Pt S) (sd : DirApproxV3KLFlat (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d))
    (hq : (z, sd) ∉ dirKLSourceException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst)
    (hacc : (dirApproxV3KLCoarsePotential (schedParams S ((Gr S).mesh p.1)) (schedParams_two_le_J S _)
      (schedParams_Nval_pos S _) ((Gr S).start p) ((Gr S).mesh p.1) z (dirApproxV3KLToSeeds sd) score).accepted = true) :
    CoarseCert S prior score ((Gr S).mesh p.1) ((Gr S).start p) (z, sd) := by
  have hF : S.hF < (Gr S).mesh p.1 := (Gr S).hF_lt_mesh hp
  have hhi : (Gr S).mesh p.1 ≤ S.hC := (Gr S).mesh_le_hC p.1
  have h4 := (Gr S).start_add_four_le hp
  have hu := KLParamTable.hu_of_four S hF.le (umax := (Gr S).uMax) h4
  have hg := dirKLSource_good_of_accepted L.cal hF.le hhi prior score ((Gr S).start p) le_rfl hq
    (dirKLMs_acc_of_accepted hacc (S.prec_pos _))
  exact ⟨dirKLSourceException_start S _ prior score _ hq,
    dirKLPred_certificates L.cal hF.le hhi prior L.hprior score L.hscore ((Gr S).start p)
      (Gr S).uMax εsc L.hass hu hF (z,sd) hg hacc⟩

/-- The literal exception contains the old exception `dirKLMsException` on every coarse interval (`dirKLMsException_subset_lit`):
outside `coarseExLegacy` the history is outside `dirKLMsException`. -/
theorem not_mem_dirKLMsException_of_not_coarseExLegacy (L : ApproxLayer S prior score (Gr S).uMax εsc) {p : Σ _ : ℕ, ℕ}
    (hp : p ∈ (Gr S).coarse) {x : Pt S × Seeds S} (hx : x ∉ coarseExLegacy S prior score p) :
    (x.1, seedAt S x.2 p) ∉ dirKLMsException S ((Gr S).mesh p.1) prior score ((Gr S).start p) :=
  not_mem_dirKLMsException_of_not_lit L.cal (le_of_lt ((Gr S).hF_lt_mesh hp)) ((Gr S).mesh_le_hC p.1) prior score _
    le_rfl hx

/-- **Claim B, boundary steps**: outside the per-step exception the boundary step is certified. -/
theorem boundaryCert_of_not_ex (L : ApproxLayer S prior score (Gr S).uMax εsc) {b : ℕ}
    (hb : b < (Gr S).boundaryCount) (z : Pt S)
    (hz : z ∉ bndEx S prior score b) :
    BoundaryCert S prior score ((Gr S).boundaryPiece b).left ((Gr S).boundaryPiece b).length z := by
  have hlt := V3Comparison.boundaryPiece_left_lt (Gr S) hb
  have hpos : 0 < ((Gr S).boundaryPiece b).length := by
    have h1 := (Gr S).initialPiece_left_lt_right (k := (Gr S).rootCount + b) (by
      unfold V3Grid.initialCount; omega)
    rw [(Gr S).initialPiece_boundary b hb] at h1
    unfold V3Piece.length
    linarith
  have hle : ((Gr S).boundaryPiece b).length ≤ S.hF := (Gr S).boundaryPiece_length_le b
  have hsδ : ((Gr S).boundaryPiece b).left ≤ -Real.log S.data.delta / 2 :=
    (uMax_Gr S) ▸ hlt.le
  exact (boundary_step_approx S prior score L.hscore (umax := (Gr S).uMax) (εsc := εsc) hpos hle L.hass hlt.le L.hcm
    L.hCm hsδ L.hd (0 : Measure (Pt S)) (Measure.zero_le _)).1 z hz

end ClaimB

section Claims

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S)

/-- The score cost `φ_u(z) = |m̂_u(z) - m_u(z)|²` (the normalized approximate posterior mean against the exact one). -/
def scoreCost (u : ℝ) (z : Pt S) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score) u z‖ ^ 2)

/-- **`Cert`**: the record is a corrector record on a potential interval whose starting point and candidate (or cached estimate,
on a boundary interval) are certified: the hypotheses of Claim A. -/
def CertRec (r : Rec S) : Prop :=
  r.phase = 2 ∧ Item.valid S r.cur ∧
    (r.cur.1 = 0 → CoarseCert S prior score ((Gr S).mesh r.cur.2.1) ((Gr S).start (Item.toCoarse r.cur))
      (r.z, seedAt S r.sd (Item.toCoarse r.cur))) ∧
    (r.cur.1 = 1 → BoundaryCert S prior score ((Gr S).boundaryPiece r.cur.2.1).left
      ((Gr S).boundaryPiece r.cur.2.1).length r.z)

variable (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)]

/-- **Claim A** (`claim:local`, `prop:corrector`) as a hypothesis on the corrector kernels `Kc`: for a certified starting point
(and candidate), the squared Hellinger distance between the corrector sample `Kc c (z, sd)` and the exact transition over the
interval of `c` from `z` is at most `a_loc + (C_A/η) ∫_{(s, s+h]} E_{exact}|m̂_u - m_u|² du` (in the form of `eq:local-error` with the
cost `φ_u = |m̂_u - m_u|²`, which is at least `min{·, R_h²}`, and `1/η ≥ 1/η_I`). -/
def ClaimAHyp (CA η aLoc : ℝ) : Prop :=
  ∀ (c : Item) (z : Pt S) (sd : Seeds S), Item.valid S c →
    (c.1 = 0 → CoarseCert S prior score ((Gr S).mesh c.2.1) ((Gr S).start (Item.toCoarse c))
      (z, seedAt S sd (Item.toCoarse c))) →
    (c.1 = 1 → BoundaryCert S prior score ((Gr S).boundaryPiece c.2.1).left ((Gr S).boundaryPiece c.2.1).length z) →
    ENNReal.ofReal (squaredHellinger (tf.Tr (Item.start S c) (Item.stop S c, z)) (Kc c (z, sd))) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) *
        ∫⁻ u in Set.Ioc (Item.start S c) (Item.stop S c),
          ∫⁻ w, scoreCost prior score u w ∂tf.Tr (Item.start S c) (u, z)

end Claims

end SqrtDiffusion.Algorithm.V3Sampler
