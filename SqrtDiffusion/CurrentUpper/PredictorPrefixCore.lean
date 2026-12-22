import SqrtDiffusion.CurrentUpper.PredictorPath
import Mathlib.Analysis.Calculus.MeanValue

/-! Closed-cell causal induction with the sharp constant one half. Each
cell can use only already constructed nodes through its left endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sharp causal prefix induction, retaining both cell endpoints. The
local callback is explicitly restricted to nodes at most the left endpoint. -/
theorem source_sharp_prefix_induction {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (z cache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity : ℝ → E) {ε : ℝ}
    (N : ℕ) (hN : N≤(J+1)*m) (hinit : exactPoint 0=z)
    (hexact : ∀ t∈Icc (0:ℝ) H,HasDerivWithinAt exactPoint (exactVelocity t) (Icc 0 H) t)
    (hlocal : let mesh := squareMesh H m J r hm hr
      let W := squareWeights H m J r hm hr
      ∀ i<N,(∀ k ≤ i,‖position mesh z cache oracle k-exactPoint (mesh.time k)‖≤mesh.time k*ε/2) →
      ∀ t∈Icc (mesh.time i) (mesh.time (i+1)),
        ‖causalVelocity mesh W z cache oracle i t-exactVelocity t‖≤ε/2) :
    let mesh := squareMesh H m J r hm hr
    let W := squareWeights H m J r hm hr
    (∀ k≤N,‖position mesh z cache oracle k-exactPoint (mesh.time k)‖≤mesh.time k*ε/2) ∧
    (∀ i<N,∀ t∈Icc (mesh.time i) (mesh.time (i+1)),
      ‖causalPoint mesh W z cache oracle i t-exactPoint t‖≤t*ε/2 ∧
      ‖causalVelocity mesh W z cache oracle i t-exactVelocity t‖≤ε/2) := by
  intro mesh W
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)
  have hzero : mesh.time 0=0 := elapsedTime_zero H m J
  have htime (i : ℕ) (hi : i≤N) : mesh.time i∈Icc (0:ℝ) H :=
    ⟨hzero ▸ hclock.monotone (Nat.zero_le i),(hclock.monotone (hi.trans hN)).trans_eq (elapsedTime_terminal H J hm)⟩
  have hcell (i : ℕ) (hi : i<N)
      (hp : ∀ k ≤ i,‖position mesh z cache oracle k-exactPoint (mesh.time k)‖≤mesh.time k*ε/2)
      (t : ℝ) (ht : t∈Icc (mesh.time i) (mesh.time (i+1))) :
      ‖causalPoint mesh W z cache oracle i t-exactPoint t‖≤t*ε/2 ∧
      ‖causalVelocity mesh W z cache oracle i t-exactVelocity t‖≤ε/2 := by
    have hv := hlocal i hi hp
    have hsub : Icc (mesh.time i) (mesh.time (i+1))⊆Icc (0:ℝ) H :=
      Icc_subset_Icc (htime i hi.le).1 (htime (i+1) (by omega)).2
    have hd (u : ℝ) (hu : u∈Icc (mesh.time i) (mesh.time (i+1))) :
        HasDerivWithinAt (fun u => causalPoint mesh W z cache oracle i u-exactPoint u)
          (causalVelocity mesh W z cache oracle i u-exactVelocity u)
          (Icc (mesh.time i) (mesh.time (i+1))) u :=
      (hasDerivAt_causalPoint mesh W z cache oracle i u (ne_of_gt (elapsedTime_lt_succ hH hm J i))).hasDerivWithinAt.sub
        ((hexact u (hsub hu)).mono hsub)
    have hnorm := (convex_Icc (mesh.time i) (mesh.time (i+1))).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hv (show mesh.time i∈Icc (mesh.time i) (mesh.time (i+1)) from ⟨le_rfl,(hclock (Nat.lt_succ_self i)).le⟩) ht
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1),causalPoint_left mesh W z cache oracle i hzero] at hnorm
    refine ⟨?_,hv t ht⟩
    have hn := (norm_add_le _ _).trans (add_le_add hnorm (hp i le_rfl))
    have he : (causalPoint mesh W z cache oracle i t-exactPoint t)-
        (position mesh z cache oracle i-exactPoint (mesh.time i))+
        (position mesh z cache oracle i-exactPoint (mesh.time i))=
        causalPoint mesh W z cache oracle i t-exactPoint t := by abel
    rw [he] at hn
    nlinarith only [hn]
  have hnodes (k : ℕ) : k≤N →
      ‖position mesh z cache oracle k-exactPoint (mesh.time k)‖≤mesh.time k*ε/2 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => simp only [position,history,hzero,hinit,sub_self,norm_zero,zero_mul,zero_div,le_refl]
      | succ i =>
        have hp (j : ℕ) (hj : j ≤ i) :
            ‖position mesh z cache oracle j-exactPoint (mesh.time j)‖≤mesh.time j*ε/2 :=
          ih j (by omega) (by omega)
        have hbound := (hcell i (by omega) hp (mesh.time (i+1)) ⟨(hclock (Nat.lt_succ_self i)).le,le_rfl⟩).1
        rw [causalPoint_right mesh W z cache oracle i (ne_of_gt (elapsedTime_lt_succ hH hm J i))] at hbound
        exact hbound
  exact ⟨hnodes,fun i hi t ht => hcell i hi (fun k hk => hnodes k (hk.trans hi.le)) t ht⟩

end SqrtDiffusion.CurrentUpper
