import SqrtDiffusion.CurrentUpper.PredictorCellError

/-! A local cell uses accurate queries strictly before the prefix endpoint,
source startup consistency, and the full posterior neighborhood already
proved at its earlier nodes. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal Set
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derive the sharp local velocity bound solely from earlier position
bounds and actual real-node accuracy. Startup residuals require no oracle. -/
theorem source_local_speed_from_accuracy {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (z cache trueCache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity centered : ℝ → E) (posterior : ℝ → E → E)
    {N : ℕ} (hN : N≤(J+1)*m) {ε c L : ℝ} (hε : 0≤ε) (hc : 0≤c) (hL : 0≤L)
    (hcmargin : 94*c≤1/32) (hshort : 23*L*H≤1/2)
    (hcenter : ∀ u,exactVelocity u=Real.exp u • trueCache+centered u)
    (hcache : ∀ u∈Icc (0:ℝ) H,‖Real.exp u • (cache-trueCache)‖≤2*c*ε)
    (hstartup : ∀ u∈Icc (0:ℝ) (elapsedTime H m J m),‖centered u‖≤ε/800)
    (hnode : let mesh := squareMesh H m J r hm hr
      let raw := sourceOracle mesh cache oracle
      ∀ k,m ≤ k → k<N →
        ‖oracle k (position mesh z cache raw k)-posterior (mesh.time k) (position mesh z cache raw k)‖≤2*c*ε)
    (hnear : ∀ u∈Icc (0:ℝ) H,∀ x,‖x-exactPoint u‖≤H*ε →
      ‖posterior u x-exactVelocity u‖≤L*‖x-exactPoint u‖)
    (hconsist : let mesh := squareMesh H m J r hm hr
      ∀ i<N,m ≤ i → ∀ θ∈Icc (0:ℝ) 1,
        ‖vectorInterpolate SquareSpaced.node (fun j => centered (mesh.time (mesh.stencil i j))) θ-
          centered (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ)‖≤ε/16) :
    let mesh := squareMesh H m J r hm hr
    let raw := sourceOracle mesh cache oracle
    ∀ i<N,(∀ k ≤ i,‖position mesh z cache raw k-exactPoint (mesh.time k)‖≤mesh.time k*ε/2) →
      ∀ t∈Icc (mesh.time i) (mesh.time (i+1)),
        ‖causalVelocity mesh (squareWeights H m J r hm hr) z cache raw i t-exactVelocity t‖≤ε/2 := by
  intro mesh raw i hi hp t ht
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)
  have hzero : mesh.time 0=0 := elapsedTime_zero H m J
  have htime (k : ℕ) (hk : k≤(J+1)*m) : mesh.time k∈Icc (0:ℝ) H :=
    ⟨hzero ▸ hclock.monotone (Nat.zero_le k),(hclock.monotone hk).trans_eq (elapsedTime_terminal H J hm)⟩
  have htH : t∈Icc (0:ℝ) H :=
    ⟨(htime i (hi.le.trans hN)).1.trans ht.1,ht.2.trans (htime (i+1) (by omega)).2⟩
  have hcache' : ‖Real.exp t • cache+centered t-exactVelocity t‖≤2*c*ε := by
    rw [hcenter]
    simpa only [smul_sub,add_sub_add_right_eq_sub] using hcache t htH
  by_cases him : i<m
  · have hv : causalVelocity mesh (squareWeights H m J r hm hr) z cache raw i t=Real.exp t • cache := by
      simp only [causalVelocity,show i<mesh.startup from him,ite_true]
    rw [hv,hcenter]
    have hs : ‖centered t‖≤ε/800 := hstartup t
      ⟨htH.1,ht.2.trans (hclock.monotone (Nat.succ_le_of_lt him))⟩
    have he : Real.exp t • cache-(Real.exp t • trueCache+centered t)=
        Real.exp t • (cache-trueCache)-centered t := by rw [smul_sub]; abel
    rw [he]
    have hb := (norm_sub_le _ _).trans (add_le_add (hcache t htH) hs)
    have hcε := mul_le_mul_of_nonneg_right hcmargin hε
    nlinarith only [hb,hcε,hc,hε]
  · have hmi : m ≤ i := Nat.le_of_not_gt him
    let radius := H*ε/2
    let err := L*radius+(4*c+1/800)*ε
    have hradius : 0≤radius := by positivity
    have herr : 0≤err := by positivity
    have hdata (j : Fin (r+1)) :
        ‖datum mesh cache raw (history mesh z cache raw i) (mesh.stencil i j)-
          centered (mesh.time (mesh.stencil i j))‖≤err := by
      let k := mesh.stencil i j
      have hki : k ≤ i := mesh.prior i j
      have hkN : k<N := hki.trans_lt hi
      have htk := htime k (hkN.le.trans hN)
      by_cases hkm : k<m
      · have hd : datum mesh cache raw (history mesh z cache raw i) k=0 :=
          source_datum_startup mesh cache oracle _ hkm
        change ‖datum mesh cache raw (history mesh z cache raw i) k-centered (mesh.time k)‖≤err
        rw [hd,zero_sub,norm_neg]
        have hs := hstartup (mesh.time k) ⟨htk.1,hclock.monotone hkm.le⟩
        exact hs.trans (by dsimp only [err]; nlinarith only [mul_nonneg hL hradius,mul_nonneg hc hε])
      · have hmk : m ≤ k := Nat.le_of_not_gt hkm
        have hk0 : k≠0 := by omega
        let x := position mesh z cache raw k
        let u := mesh.time k
        have hdist : ‖x-exactPoint u‖≤radius := (hp k hki).trans
          (by dsimp only [radius]; nlinarith only [mul_le_mul_of_nonneg_right htk.2 hε])
        have hdist' : ‖x-exactPoint u‖≤H*ε := hdist.trans (by dsimp only [radius]; nlinarith only [mul_nonneg hH.le hε])
        have hO := hnode k hmk hkN
        have hP := (hnear u htk x hdist').trans (mul_le_mul_of_nonneg_left hdist hL)
        have hK := hcache u htk
        have he : datum mesh cache raw (history mesh z cache raw i) k-centered u=
            (oracle k x-posterior u x)+(posterior u x-exactVelocity u)-
              Real.exp u • (cache-trueCache) := by
          simp only [datum,hk0,ite_false,history_eq_position mesh z cache raw hki,
            raw,sourceOracle,show ¬k<mesh.startup from not_lt.mpr hmk,ite_false]
          rw [hcenter,smul_sub]
          dsimp only [x,u]
          abel
        change ‖datum mesh cache raw (history mesh z cache raw i) k-centered u‖≤err
        rw [he]
        have hb := (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hO hP)) hK)
        dsimp only [err]
        nlinarith only [hb,hε]
    let θ := (t-mesh.time i)/(mesh.time (i+1)-mesh.time i)
    have hstep : 0<mesh.time (i+1)-mesh.time i := sub_pos.2 (hclock (Nat.lt_succ_self i))
    have hθ0 : 0≤θ := div_nonneg (sub_nonneg.2 ht.1) hstep.le
    have hθ1 : θ≤1 := (div_le_iff₀ hstep).2 (by linarith only [ht.2])
    have heval : mesh.time i+(mesh.time (i+1)-mesh.time i)*θ=t := by dsimp only [θ]; field_simp; ring
    have hfit := hconsist i hi hmi θ ⟨hθ0,hθ1⟩
    rw [heval] at hfit
    have hb := source_cell_error_from_datums hm hr z cache raw exactVelocity centered hmi
      (show θ=(t-elapsedTime H m J i)/(elapsedTime H m J (i+1)-elapsedTime H m J i) from rfl)
      hθ0 hθ1 herr hcache' hdata hfit
    have hs : 23*L*radius≤ε/4 := by
      have ht := mul_le_mul_of_nonneg_right hshort hε
      dsimp only [radius]
      nlinarith only [ht]
    exact hb.trans (source_cell_error_margin hε hcmargin hs)

end SqrtDiffusion.CurrentUpper
