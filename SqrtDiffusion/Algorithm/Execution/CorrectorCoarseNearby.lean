import SqrtDiffusion.Algorithm.Execution.CorrectorResidualJumps
import SqrtDiffusion.Legacy.Predictor.CoarseNearbyGeometry

/-! Actual half-open coarse selection crosses at most one join in the nearby window. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}

/-- Select the actual panel, including the left extension at final time. -/
theorem coarseStoredDerivative_exists_panel (hJ : 2 ≤ J) (s : ℝ) {h u : ℝ}
    (hh : 0 < h) (m : EuclideanSpace ℝ ι) (values : CoarseArray J ι)
    (hu : u ∈ Icc (s+directCoarseStartup J h) (s+h)) :
    ∃ i : Fin J, u ∈ directCoarsePanel J s h i ∧
      coarseStoredDerivative hJ s h m (some values) u =
        coarseStoredPanelDerivative hJ s (h := h) m values i u := by
  by_cases he : u = s+h
  · let i : Fin J := ⟨J-1, by omega⟩
    have hi : i.succ = Fin.last J := Fin.ext (by simp [i]; omega)
    refine ⟨i, ?_, ?_⟩
    · rw [he, ← directCoarseEndpoint_last J s h, ← hi]
      exact ⟨(sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le, le_rfl⟩
    · simpa only [he] using coarseStoredDerivative_final hJ s (h := h) m values
  · obtain ⟨i, hi⟩ := exists_directCoarsePanel_halfOpen hJ s hh
      ⟨hu.1, lt_of_le_of_ne hu.2 he⟩
    exact ⟨i, ⟨hi.1, hi.2.le⟩, coarseStoredDerivative_active hJ s hh m values hi⟩

/-- Literal lower half-open selection is what sharpens the crossing count to one. -/
theorem directCoarsePanel_nearby_selected_indices (s : ℝ) {h u v : ℝ}
    (hh : 0 < h) (huv : u < v) (hratio : v-s ≤ 2*(u-s))
    (i j : Fin J)
    (hi : u ∈ Ico (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ))
    (hj : v ∈ directCoarsePanel J s h j) :
    i.val ≤ j.val ∧ j.val ≤ i.val+1 := by
  have hd := directCoarseStartup_pos J hh
  constructor
  · by_contra hn
    have hji : j.succ ≤ i.castSucc := by simp only [Fin.le_iff_val_le_val]; simp; omega
    have he := (directCoarseEndpoint_strictMono J s hh).monotone hji
    linarith [hj.2, hi.1]
  · by_contra hn
    have hij : i.val+2 ≤ j.val := by omega
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hij) hd.le
    norm_num [pow_add] at hp
    have hl := hi.2
    have hr := hj.1
    simp only [directCoarseEndpoint, Fin.val_succ, Fin.val_castSucc, pow_succ] at hl hr
    nlinarith

/-- A local actual polynomial has the common nearby-window Lipschitz rate. -/
theorem coarseStoredPanelCorrection_nearby_lipschitz (hJ : 2 ≤ J) (s h : ℝ)
    (m : EuclideanSpace ℝ ι) (values : CoarseArray J ι) (hh : 0 < h)
    {eta tau M x y w : ℝ} (htau : 0 < tau) (heta : eta ≤ 1/2) (hM : 0 ≤ M)
    (i : Fin J) (hx : x ∈ directCoarsePanel J s h i)
    (hy : y ∈ directCoarsePanel J s h i) (hxy : x ≤ y)
    (hw : w ∈ directCoarsePanel J s h i)
    (hwindow : w ∈ Icc (s+(1-eta)*tau) (s+tau))
    (hOmega : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m‖ ≤ M) :
    ‖(coarseStoredPanelDerivative hJ s (h := h) m values i y - Real.exp (y-s) • m) -
      (coarseStoredPanelDerivative hJ s (h := h) m values i x - Real.exp (x-s) • m)‖ ≤
      (16 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) * M / tau) * (y-x) := by
  let a := directCoarseEndpoint J s h i.castSucc
  let b := directCoarseEndpoint J s h i.succ
  let f := fun t => coarseStoredPanelDerivative hJ s (h := h) m values i t - Real.exp (t-s) • m
  have hf : f = lobattoInterpolate hJ a b (values i) := by
    funext t; simp [f, a, b, coarseStoredPanelDerivative]
  have hd : Differentiable ℝ f := by
    rw [hf]
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
    exact fun t => (retained_hasDerivAt_lobattoInterpolate (by omega : 0 < N) a b (values i) t).differentiableAt
  have hwidth : tau/4 ≤ b-a := directCoarsePanel_width_ge_nearby s h htau.le heta i hw hwindow
  have hpos : 0 < b-a := directCoarsePanel_width_pos J s hh i
  let A := 4 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrate : A/(b-a) ≤ 4*A/tau := by
    apply (div_le_div_iff₀ hpos htau).2
    nlinarith
  have hb : ∀ t ∈ Icc a b, ‖deriv f t‖ ≤ 4*A/tau := by
    intro t ht
    have hl := coarseStoredPanelCorrection_deriv_bound hJ s h m hh values i ht hOmega
    have he : 4 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) / (b-a) * M = A/(b-a) := by dsimp [A]; ring
    change ‖deriv f t‖ ≤ 4 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) / (b-a) * M at hl
    rw [he] at hl
    have hl' : ‖deriv f t‖ ≤ A/(b-a) := hl
    exact hl'.trans hrate
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f)
    (s := Icc a b) (C := 4*A/tau) (x := x) (y := y)
    (fun t _ => hd t) hb (convex_Icc a b) hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hl
  convert hl using 1
  dsimp [f, A]
  ring

/-- The actual coarse correction at the source's two times crosses at most one join.
The prior moment and global AE residual certificate pay exactly the jump term. -/
theorem coarseStoredCorrection_nearby_bound (hJ : 2 ≤ J) (s h : ℝ)
    (z m : EuclideanSpace ℝ ι) (values : CoarseArray J ι)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hh : 0 < h)
    {eta tau M epsilon : ℝ} (heta : 0 ≤ eta) (heta2 : eta ≤ 1/2)
    (htau : tau ∈ Icc 0 h)
    (hOmega : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m‖ ≤ M)
    (hres : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t -
        Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)‖ ≤ epsilon) :
    ‖(coarseStoredDerivative hJ s h m (some values) (s+tau) - Real.exp tau • m) -
      (coarseStoredDerivative hJ s h m (some values) (s+(1-eta)*tau) - Real.exp ((1-eta)*tau) • m)‖ ≤
      16 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) * M * eta + 2*epsilon := by
  let u := s+(1-eta)*tau
  let v := s+tau
  let c := s+directCoarseStartup J h
  let q := fun t => coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m
  let f := fun (i : Fin J) t => coarseStoredPanelDerivative hJ s (h := h) m values i t - Real.exp (t-s) • m
  let i0 : Fin J := ⟨0, by omega⟩
  have heps : 0 ≤ epsilon := (norm_nonneg _).trans
    (coarseStoredStartup_residual_bound hJ s h z m prior hprior values hh hres)
  have hM : 0 ≤ M := by
    have hi : directCoarseEndpoint J s h i0.castSucc ∈ directCoarsePanel J s h i0 :=
      ⟨le_rfl, (sub_pos.mp (directCoarsePanel_width_pos J s hh i0)).le⟩
    have hb := coarseStoredPanelCorrection_deriv_bound hJ s h m hh values i0 hi hOmega
    have hp : 0 < 4 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) /
        (directCoarseEndpoint J s h i0.succ - directCoarseEndpoint J s h i0.castSucc) := by
      have hJpos : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
      exact div_pos (by positivity) (directCoarsePanel_width_pos J s hh i0)
    exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hb) hp
  have huv : u ≤ v := by dsimp [u,v]; nlinarith [mul_nonneg heta htau.1]
  have hus : s ≤ u := by dsimp [u]; nlinarith [mul_nonneg (show 0 ≤ 1-eta by linarith) htau.1]
  have hvend : v ≤ s+h := by dsimp [v]; linarith [htau.2]
  have hratio : v-s ≤ 2*(u-s) := by dsimp [u,v]; nlinarith [mul_nonneg (show 0 ≤ (1:ℝ)/2-eta by linarith) htau.1]
  have hgoal : ‖q v-q u‖ ≤ 16 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) * M * eta + 2*epsilon := by
    by_cases he : u=v
    · rw [he, sub_self, norm_zero]; positivity
    have hstrict : u<v := lt_of_le_of_ne huv he
    have htpos : 0<tau := by dsimp [u,v] at hstrict; nlinarith [htau.1]
    let C := 16 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) * M / tau
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hfinish : C*(v-u) = 16 * Real.exp 1 * (J:ℝ) * ((J:ℝ)+1) * M * eta := by
      dsimp [C,u,v]; field_simp; ring
    have hlocal (i : Fin J) {x y w : ℝ}
        (hx : x ∈ directCoarsePanel J s h i) (hy : y ∈ directCoarsePanel J s h i)
        (hxy : x≤y) (hw : w ∈ directCoarsePanel J s h i) (hwin : w ∈ Icc u v) :
        ‖f i y-f i x‖ ≤ C*(y-x) :=
      coarseStoredPanelCorrection_nearby_lipschitz hJ s h m values hh htpos heta2 hM i hx hy hxy hw hwin hOmega
    by_cases hustart : u<c
    · have hqu : q u=0 := by dsimp [q]; rw [coarseStoredDerivative_before_startup hJ s hh m values hustart]; simp
      by_cases hvstart : v<c
      · have hqv : q v=0 := by dsimp [q]; rw [coarseStoredDerivative_before_startup hJ s hh m values hvstart]; simp
        rw [hqu,hqv,sub_self,norm_zero]; positivity
      · have hcv : c≤v := le_of_not_gt hvstart
        obtain ⟨j,hj,heq⟩ := coarseStoredDerivative_exists_panel hJ s hh m values ⟨hcv,hvend⟩
        have hj0 : j=i0 := by
          have hd := directCoarseStartup_pos J hh
          have hleft := hj.1
          by_contra hn
          have hjpos : 1 ≤ j.val := by
            have hne : j.val ≠ 0 := by
              intro hz
              apply hn
              exact Fin.ext hz
            omega
          have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hjpos) hd.le
          simp only [directCoarseEndpoint, Fin.val_castSucc] at hleft
          dsimp [c] at hustart
          norm_num at hp
          linarith
        subst j
        have hc : c ∈ directCoarsePanel J s h i0 := by
          have he : c=directCoarseEndpoint J s h i0.castSucc := by simp [c,i0]
          rw [he]; exact ⟨le_rfl,(sub_pos.mp (directCoarsePanel_width_pos J s hh i0)).le⟩
        have hl := hlocal i0 hc hj hcv hj ⟨huv,le_rfl⟩
        have hjump : ‖f i0 c‖ ≤ 2*epsilon := by
          have hb := coarseStoredStartup_jump_le hJ s h z m prior hprior values hh hres
          simpa only [f, norm_sub_rev] using hb
        have hqv : q v=f i0 v := by dsimp [q,f]; rw [heq]
        rw [hqu,hqv,sub_zero]
        calc
          _ ≤ ‖f i0 v-f i0 c‖ + ‖f i0 c‖ := norm_le_norm_sub_add _ _
          _ ≤ C*(v-c)+2*epsilon := add_le_add hl hjump
          _ ≤ C*(v-u)+2*epsilon := by nlinarith [mul_nonneg hC (sub_nonneg.mpr hustart.le)]
          _ = _ := by rw [hfinish]
    · have hcu : c≤u := le_of_not_gt hustart
      obtain ⟨i,hi⟩ := exists_directCoarsePanel_halfOpen hJ s hh ⟨hcu,hstrict.trans_le hvend⟩
      obtain ⟨j,hj,heqj⟩ := coarseStoredDerivative_exists_panel hJ s hh m values ⟨hcu.trans huv,hvend⟩
      have heqi := coarseStoredDerivative_active hJ s hh m values hi
      have hqi : q u=f i u := by dsimp [q,f]; rw [heqi]
      have hqj : q v=f j v := by dsimp [q,f]; rw [heqj]
      have hij := directCoarsePanel_nearby_selected_indices s hh hstrict hratio i j hi hj
      have hi' : u ∈ directCoarsePanel J s h i := ⟨hi.1,hi.2.le⟩
      rw [hqi,hqj]
      by_cases heij : i=j
      · subst j
        have hl := hlocal i hi' hj huv hi' ⟨le_rfl,huv⟩
        calc
          _ ≤ C*(v-u) := hl
          _ ≤ C*(v-u)+2*epsilon := by linarith
          _ = _ := by rw [hfinish]
      · have hadj : j.val=i.val+1 := by have hne : i.val ≠ j.val := fun he => heij (Fin.ext he); omega
        let t := directCoarseEndpoint J s h i.succ
        have htj : t=directCoarseEndpoint J s h j.castSucc := directCoarsePanel_shared_endpoint J s h hadj
        have hut : u≤t := hi.2.le
        have htv : t≤v := by rw [htj]; exact hj.1
        have hti : t ∈ directCoarsePanel J s h i :=
          ⟨(sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le,le_rfl⟩
        have htjmem : t ∈ directCoarsePanel J s h j := by
          rw [htj]; exact ⟨le_rfl,(sub_pos.mp (directCoarsePanel_width_pos J s hh j)).le⟩
        have hl := hlocal i hi' hti hut hi' ⟨le_rfl,huv⟩
        have hr := hlocal j htjmem hj htv hj ⟨huv,le_rfl⟩
        have hjump : ‖f j t-f i t‖ ≤ 2*epsilon := by
          have hb := coarseStoredPanel_jump_le hJ s h z m prior hprior values hh i j hadj hres
          simpa only [f, sub_sub_sub_cancel_right, norm_sub_rev] using hb
        calc
          _ ≤ ‖f j v-f j t‖ + ‖f j t-f i t‖ + ‖f i t-f i u‖ := by
            calc
              _ = ‖(f j v-f j t)+(f j t-f i t)+(f i t-f i u)‖ := by congr 1; abel
              _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ C*(v-t)+2*epsilon+C*(t-u) := add_le_add (add_le_add hr hjump) hl
          _ = C*(v-u)+2*epsilon := by ring
          _ = _ := by rw [hfinish]
  simpa only [q,u,v,add_sub_cancel_left] using hgoal

end SqrtDiffusion.Algorithm.Execution
