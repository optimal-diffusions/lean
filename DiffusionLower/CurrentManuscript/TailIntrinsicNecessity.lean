import DiffusionLower.CurrentManuscript.TailIntrinsicPair
import DiffusionLower.CurrentManuscript.TailIntrinsicCalibration
import DiffusionLower.CurrentManuscript.TailPairAccuracySmall

/-! Necessary accuracy on the intrinsic class, even for simultaneously O(k/t)-Lipschitz score fields. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace DiffusionLower.CurrentManuscript

theorem necessary_intrinsic_hellinger_of_tail {d : ℕ} (hd : 1 ≤ d) {δ R β h esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k)
    (hβsmall : β ≤ Real.exp (-64)) (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hJk : Real.log (R/(Real.sqrt δ/4)) ≤ k) (hε : 0 ≤ ε) (hsep : 3072*ε^2 < h^2*β)
    (S : Set (Input d k δ esc)) (hClass : allTimeIntrinsicSpatialClass d k δ esc 258 ⊆ S)
    (hG : PairHellingerGuarantee S ε) : esc^2 < 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  let W := currentIntrinsicTailPair hd hδ hδ' haR hβ hβ' hR hJ hh hh' (le_of_not_gt hn)
    hk hCover hJk hβsmall hspan
  obtain ⟨M,hp,hq⟩ := hG W.P W.Q (hClass W.spatialP) (hClass W.spatialQ) W.same
  have hc := W.common_output_hellinger hβ hh hε (M : Measure (Euc d)) hp hq
  exact (not_le_of_gt hsep) hc

theorem necessary_intrinsic_tv_of_tail {d : ℕ} (hd : 1 ≤ d) {δ R β h esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k)
    (hβsmall : β ≤ Real.exp (-64)) (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4)))
    (hJk : Real.log (R/(Real.sqrt δ/4)) ≤ k) (hsep : 16*ε < h*β)
    (S : Set (Input d k δ esc)) (hClass : allTimeIntrinsicSpatialClass d k δ esc 258 ⊆ S)
    (hG : PairTVGuarantee S ε) : esc^2 < 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) := by
  by_contra hn
  let W := currentIntrinsicTailPair hd hδ hδ' haR hβ hβ' hR hJ hh hh' (le_of_not_gt hn)
    hk hCover hJk hβsmall hspan
  obtain ⟨M,hp,hq⟩ := hG W.P W.Q (hClass W.spatialP) (hClass W.spatialQ) W.same
  have hc := W.common_output_tv (M : Measure (Euc d)) hp hq
  exact (not_le_of_gt hsep) hc

theorem necessary_intrinsic_hellinger {d : ℕ} (hd : 1 ≤ d) {δ esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (S : Set (Input d k δ esc)) (hClass : allTimeIntrinsicSpatialClass d k δ esc 258 ⊆ S)
    (hG : PairHellingerGuarantee S ε) :
    esc^2*min k (Real.log ((d:ℝ)/(δ*ε))) ≤ 327680*ε^2 := by
  let β := max (4096*ε^2) (Real.exp (-k/8))
  let h := 64*ε/Real.sqrt β
  let R := currentTailCappedRadius d δ β k
  let J := Real.log (R/(Real.sqrt δ/4))
  let L := Real.log ((d:ℝ)/(δ*ε))
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hβ,hβsmall,hfloor,hh,hh1,hmass,hL,hJL⟩ := intrinsic_hellinger_parameters hdR hδ hδ' hk hε hεsmall
  obtain ⟨haR,hR,hJ,hspan,hβ',hJcap,hCover⟩ := currentTailCapped_gates hdR hδ hδ' hk hβ hβsmall hfloor
  have hk1 : 1 ≤ k := by linarith
  have hJk : J ≤ k := by change J ≤ k/4 at hJcap; linarith
  have hsep : 3072*ε^2 < h^2*β := by rw [hmass]; nlinarith [sq_pos_of_pos hε]
  have hs := necessary_intrinsic_hellinger_of_tail hd hδ hδ' haR hβ hβ' hR hJ hh hh1 hk1 hCover
    hβsmall hspan hJk hε.le hsep S hClass hG
  have hJ0 : 0 < J := by change 1 ≤ J at hJ; linarith
  have hMin : 0 ≤ min k L := le_min (by linarith) hL.le
  have hLK : min k L ≤ 16*J := by change min k L/16 ≤ J at hJL; linarith
  have hb := scaled_tail_accuracy hβ.le hJ0 hMin hLK hs
  change h^2*β=4096*ε^2 at hmass
  calc
    _ ≤ 5*16*h^2*β := hb
    _ = 327680*ε^2 := by rw [show 5*16*h^2*β=80*(h^2*β) by ring,hmass]; ring

theorem necessary_intrinsic_tv {d : ℕ} (hd : 1 ≤ d) {δ esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (S : Set (Input d k δ esc)) (hClass : allTimeIntrinsicSpatialClass d k δ esc 258 ⊆ S)
    (hG : PairTVGuarantee S ε) :
    esc^2*min k (Real.log (Real.exp 1*(d:ℝ)/δ)) ≤ (20480/currentTailSmallWeight)*ε^2 := by
  let β := currentTailSmallWeight
  let h := 32*ε/β
  let R := currentTailCappedRadius d δ β k
  let J := Real.log (R/(Real.sqrt δ/4))
  let L := Real.log (Real.exp 1*(d:ℝ)/δ)
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hβ := currentTailSmallWeight_pos
  have hfloor : Real.exp (-k/8) ≤ β := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨haR,hR,hJ,hspan,hβ',hJcap,hCover⟩ := currentTailCapped_gates hdR hδ hδ' hk hβ le_rfl hfloor
  obtain ⟨hh,hh1,hsep,hL,_⟩ := small_tv_tail_parameters hdR hδ hδ' hε hεsmall
  have hk1 : 1 ≤ k := by linarith
  have hJk : J ≤ k := by change J ≤ k/4 at hJcap; linarith
  have hs := necessary_intrinsic_tv_of_tail hd hδ hδ' haR hβ hβ' hR hJ hh hh1 hk1 hCover
    le_rfl hspan hJk hsep S hClass hG
  have hJ0 : 0 < J := by change 1 ≤ J at hJ; linarith
  have hMin : 0 ≤ min k L := le_min (by linarith) hL.le
  have hLK : min k L ≤ 4*J := by
    have hh := intrinsic_tv_span hdR hδ hδ' hk
    change min k L/4 ≤ J at hh
    linarith
  have hb := scaled_tail_accuracy hβ.le hJ0 hMin hLK hs
  convert hb using 1
  field_simp
  ring

end DiffusionLower.CurrentManuscript
