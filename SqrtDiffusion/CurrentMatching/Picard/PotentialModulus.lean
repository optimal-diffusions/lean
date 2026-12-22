import SqrtDiffusion.CurrentMatching.Picard.PotentialFinite
import SqrtDiffusion.Predictor.NovemberPotentialDisk

/-! Standalone continuity estimates for the potential. These hold without
a K sublevel test and for every eligible segment path, not only Picard iterates. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def potentialModulusConstant : ℝ := 4000000

private theorem source_time_margins {h γ τ p : ℝ} (hh : 0≤h) (hh1 : h≤1/8)
    (hγ : 0≤γ) (hγ1 : γ≤1/4) (hτ : 0≤τ) (hτh : τ≤h) (hp : 0≤p)
    (hTime : p*h≤1/(512*(exp 1+(exp 1)^2))) :
    0≤h+2*γ*(h+τ) ∧ h+2*γ*(h+τ)≤1 ∧ h≤h+2*γ*(h+τ) ∧
      2*p*(exp 1+(exp 1)^2)*(h+2*γ*(h+τ))≤(1/32:ℝ)/4 := by
  have hMax : h+2*γ*(h+τ)≤2*h := by
    have H := mul_le_mul_of_nonneg_left (add_le_add_left hτh h) (show 0≤2*γ by positivity)
    have G := mul_le_mul_of_nonneg_right hγ1 hh
    nlinarith
  refine ⟨by positivity,by linarith,?_,?_⟩
  · linarith [mul_nonneg hγ (add_nonneg hh hτ)]
  · have H := mul_le_mul_of_nonneg_left hMax (show 0≤2*p*(exp 1+(exp 1)^2) by positivity)
    have G := (le_div_iff₀ (by positivity : 0<512*(exp 1+(exp 1)^2))).1 hTime
    nlinarith

theorem segment_curve_endpoint_bound (t u : ℂ) (g g' : ℝ → EuclideanSpace ℂ ι) (A : ℝ)
    (hDer : ∀ r∈Icc (0:ℝ) 1, HasDerivWithinAt g (g' r) (Icc (0:ℝ) 1) r)
    (hBound : ∀ r∈Ico (0:ℝ) 1, ‖g' r‖≤A*‖t-u‖) :
    ‖g 0-g 1‖≤A*‖t-u‖ := by
  rw [norm_sub_rev]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01' hDer hBound

theorem potential_displacement_modulus (s : ℝ) {D Cstart L h γ τ p A : ℝ}
    (hD : 1≤D) (hh : 0≤h) (hh1 : h≤1/8) (hγ : 0≤γ) (hγ1 : γ≤1/4)
    (hτ : 0≤τ) (hτh : τ≤h) (hp : 0≤p) (hA : A≤sqrt (512*D))
    (hTime : p*h≤1/(512*(exp 1+(exp 1)^2)))
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D Cstart L)
    {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ)
    {Δ Δ' : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖≤h*A) (hΔ' : ‖Δ'‖≤h*A) :
    |centeredPotential prior s z (t,Δ) p-centeredPotential prior s z (t,Δ') p|≤
      potentialModulusConstant*p*sqrt D*‖Δ-Δ'‖ := by
  have hm := source_time_margins hh hh1 hγ hγ1 hτ hτh hp hTime
  have hCaps := initialSet_caps prior s hD hz
  have hRad : h*A≤(h+2*γ*(h+τ))*sqrt (512*D) :=
    (mul_le_mul_of_nonneg_left hA hh).trans (mul_le_mul_of_nonneg_right hm.2.2.1 (sqrt_nonneg _))
  have H := centeredPotential_displacement_lipschitz_on_disk prior s z t Δ Δ' hp
    (by norm_num : (0:ℝ)<1/32) (by positivity : 0<512*D) hm.1 hm.2.1
    (norm_le_of_mem_centeredPicardTimeDomain hγ ht) (fun δ hδ => by
      rcases (show δ=Δ ∨ δ=Δ' by simpa only [mem_insert_iff,mem_singleton_iff] using hδ) with rfl|rfl
      · exact hΔ.trans hRad
      · exact hΔ'.trans hRad)
    hCaps.trace hm.2.2.2 hCaps.eulerInt hCaps.eulerExp
  have he : exp 1≤3 := exp_one_lt_three.le
  have hs : sqrt (512:ℝ)≤23 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have hcoef : ((8/(1/32:ℝ)+4)*p*exp 1*sqrt (512*D))≤potentialModulusConstant*p*sqrt D := by
    rw [sqrt_mul (by norm_num : (0:ℝ)≤512)]
    calc
      _≤260*p*3*(23*sqrt D) := by norm_num; gcongr
      _=17940*p*sqrt D := by ring
      _≤_ := by unfold potentialModulusConstant; nlinarith [mul_nonneg hp (sqrt_nonneg D)]
  exact H.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

theorem potential_time_modulus_along_segment (s : ℝ) {D Cstart L h γ τ p A : ℝ}
    (hD : 1≤D) (hh : 0≤h) (hh1 : h≤1/8) (hγ : 0≤γ) (hγ1 : γ≤1/4)
    (hτ : 0≤τ) (hτh : τ≤h) (hp : 0≤p) (hA : A≤sqrt (512*D))
    (hTime : p*h≤1/(512*(exp 1+(exp 1)^2)))
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D Cstart L)
    {t u : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ) (hu : u∈centeredPicardTimeDomain h γ τ)
    (g g' : ℝ → EuclideanSpace ℂ ι)
    (hSpace : ∀ r∈Icc (0:ℝ) 1, ‖g r‖≤h*A)
    (hDer : ∀ r∈Icc (0:ℝ) 1, HasDerivWithinAt g (g' r) (Icc (0:ℝ) 1) r)
    (hBound : ∀ r∈Ico (0:ℝ) 1, ‖g' r‖≤A*‖t-u‖) :
    |centeredPotential prior s z (t,g 0) p-centeredPotential prior s z (u,g 1) p|≤
      potentialModulusConstant*p*D*‖t-u‖ := by
  have hm := source_time_margins hh hh1 hγ hγ1 hτ hτh hp hTime
  have hCaps := initialSet_caps prior s hD hz
  have hRad : h*A≤(h+2*γ*(h+τ))*sqrt (512*D) :=
    (mul_le_mul_of_nonneg_left hA hh).trans (mul_le_mul_of_nonneg_right hm.2.2.1 (sqrt_nonneg _))
  have hPath : ‖g 0-g 1‖≤sqrt (512*D)*‖t-u‖ :=
    (segment_curve_endpoint_bound t u g g' A hDer hBound).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have H := centeredPotential_time_lipschitz_on_disk prior s z (t,g 0) (u,g 1) hp
    (by norm_num : (0:ℝ)<1/32) (by positivity : 0≤512*D) hm.1 hm.2.1 hCaps.trace
    (fun v hv => by
      rcases (show v=(t,g 0) ∨ v=(u,g 1) by simpa only [mem_insert_iff,mem_singleton_iff] using hv) with rfl|rfl
      · exact ⟨norm_le_of_mem_centeredPicardTimeDomain hγ ht,(hSpace 0 ⟨le_rfl,by norm_num⟩).trans hRad⟩
      · exact ⟨norm_le_of_mem_centeredPicardTimeDomain hγ hu,(hSpace 1 ⟨by norm_num,le_rfl⟩).trans hRad⟩)
    hPath hm.2.2.2 hCaps.eulerInt hCaps.eulerExp
  have he : exp 1≤3 := exp_one_lt_three.le
  have he0 : 0≤exp 1 := (exp_pos _).le
  have he9 : (exp 1)^2≤9 := by nlinarith
  have hExp15 : 2*exp 1+(exp 1)^2≤15 := by nlinarith
  have hcoef : (12/(1/32:ℝ)+12)*p*(512*D)*(2*exp 1+(exp 1)^2)≤potentialModulusConstant*p*D := by
    calc
      _≤396*p*(512*D)*15 := by
        rw [show (12/(1/32:ℝ)+12)=396 by norm_num]
        exact mul_le_mul_of_nonneg_left hExp15 (by positivity)
      _=3041280*p*D := by ring
      _≤_ := by unfold potentialModulusConstant; nlinarith [mul_nonneg hp (show 0≤D by linarith)]
  exact H.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

end SqrtDiffusion.CurrentMatching.Picard
