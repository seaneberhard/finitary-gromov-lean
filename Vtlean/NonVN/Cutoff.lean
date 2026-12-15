import Vtlean.NonVN.Regular
import Vtlean.NonVN.CutoffRadius

/-!
# A finitely supported Lipschitz cutoff in the regular representation
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {R w : ℝ}

namespace Regular

def length (S : Finset G) (x : G) : ℝ := (cayley S).dist 1 x

theorem length_iff (h : Marking S) (hR : 0 ≤ R) (x : G) :
    length S x ≤ R ↔ x ∈ ball S R := by
  simpa [length] using h.distance_iff 1 x hR

theorem length_le (h : Marking S) {s : G} (hs : s ∈ S) (x : G) :
    length S (x*s) ≤ length S x + 1 := by
  have h₀ : 0 ≤ length S x := Nat.cast_nonneg _
  exact (length_iff h (by linarith) _).mpr
    (mem_ball_mul h₀ zero_le_one ((length_iff h h₀ _).mp le_rfl) (subset_ball le_rfl hs))

def slope (S : Finset G) (R w : ℝ) (x : G) :=
  min w (max 0 (R+w-length S x))

theorem slope_off (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) (x : G)
    (hx : x ∉ ball S (R+w)) : slope S R w x = 0 := by
  have hh := lt_of_not_ge (mt (length_iff h (add_nonneg hR hw) x).mp hx)
  rw [slope,max_eq_left (by linarith),min_eq_right hw]

theorem slope_on (h : Marking S) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    slope S R w x = w := by
  have hh := (length_iff h hR x).mpr hx
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem slope_lip (h : Marking S) (R w : ℝ) {s : G} (hs : s ∈ S) (x : G) :
    slope S R w x ≤ slope S R w (x*s) + 1 := by
  have hu := length_le h hs x
  unfold slope
  simp only [min_def,max_def]
  split_ifs <;> linarith

def cutoff (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) : SquareSummable G :=
  ⟨slope S R w,mem _ (ball S (R+w)) (slope_off h hR hw)⟩

theorem cutoff_lower (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) :
    (ball S R).card*w^2 ≤ ‖cutoff h hR hw‖^2 := by
  rw [norm_sum _ (ball S (R+w)) (slope_off h hR hw)]
  change _ ≤ ∑ x ∈ ball S (R+w), slope S R w x ^ 2
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (ball_mono (le_add_of_nonneg_right hw)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_congr (s₁:=ball S R) rfl
    (show ∀ x ∈ ball S R, slope S R w x^2 = w^2 from fun x hx => by
      rw [slope_on h hR hx]),Finset.sum_const,nsmul_eq_mul]

theorem cutoff_edge (h : Marking S) (hR : 0 ≤ R) (hw : 0 ≤ w) (hw' : 1 ≤ w)
    {s : G} (hs : s ∈ S) :
    ‖(action G).delta (cutoff h hR hw) s‖^2 ≤ (ball S (R+2*w)).card := by
  have hs' := h.symm _ hs
  have hl (x : G) : length S x ≤ length S (x*s)+1 := by
    simpa using length_le h hs' (x*s)
  have hi (x : G) : slope S R w (x*s) ≤ slope S R w x + 1 := by
    simpa using slope_lip h R w hs' (x*s)
  have he (x : G) (hx : x ∉ ball S (R+2*w)) :
      (action G).delta (cutoff h hR hw) s x = 0 := by
    have ho : x ∉ ball S (R+w) := fun h' => hx (ball_mono (by linarith) h')
    have ho' : x*s ∉ ball S (R+w) := by
      intro h'
      have hu := (length_iff h (by linarith) (x*s)).mpr h'
      exact hx ((length_iff h (by linarith) x).mp (by linarith [hl x]))
    change slope S R w (x*s) - slope S R w x = 0
    rw [slope_off h hR hw _ ho',slope_off h hR hw _ ho,sub_zero]
  rw [norm_sum _ _ he]
  apply le_trans _ (show ∑ _ ∈ ball S (R+2*w), (1:ℝ) ≤ (ball S (R+2*w)).card by simp)
  refine Finset.sum_le_sum fun x _ => ?_
  change (slope S R w (x*s)-slope S R w x)^2 ≤ 1
  nlinarith [mul_nonneg (sub_nonneg.mpr (hi x)) (sub_nonneg.mpr (slope_lip h R w hs x))]

theorem translated_norm (f : SquareSummable G) (hR : 0 ≤ R)
    (hf : ∀ x ∉ ball S R, f x = 0) (y : G) (hy : y ∉ ball S (R+R)) :
    ‖f - translate y f‖^2 = 2*‖f‖^2 := by
  have ho : ⟪f,translate y f⟫ = 0 := by
    rw [lp.inner_eq_tsum]
    refine Eq.trans (tsum_congr ?_) tsum_zero
    intro x
    rw [Real.inner_apply,apply_translate]
    by_cases hx : x ∈ ball S R
    · have hn : y⁻¹*x ∉ ball S R := by
        intro he
        apply hy
        simpa using mem_ball_mul hR hR hx (mem_ball_inv he)
      rw [hf _ hn,mul_zero]
    · rw [hf _ hx,zero_mul]
  rw [norm_sub_sq_real,ho,LinearIsometry.norm_map]
  ring

theorem translated_energy (h : Marking S) (f : SquareSummable G) (y : G) {B : ℝ}
    (hf : ∀ s ∈ S, ‖(action G).delta f s‖^2 ≤ B) :
    (action G).dirichlet S (f-translate y f) ≤ 2*B := by
  have hi : avg S (fun s => ‖(action G).delta (f-translate y f) s‖^2) ≤ 4*B := by
    refine le_trans (avg_le ?_) (avg_const h (4*B)).le
    intro s hs
    have he : (action G).delta (f-translate y f) s =
        (action G).delta f s - (action G).delta (translate y f) s := by
      unfold Rotation.delta
      rw [map_sub]
      abel
    rw [he,delta_translate]
    apply (Info.squared_triangle _ _).trans
    rw [LinearIsometry.norm_map]
    linarith [hf s hs]
  rw [Rotation.energy_identity _ h,←Rotation.D_apply] at hi
  unfold Rotation.dirichlet
  linarith

theorem small_vector {C x V : ℝ} {k : ℕ} (h : Marking S) (hr : Regime C x V k)
    (hv : volume S (exp x) ≤ V) (hn : ¬∀ g, g ∈ ball S (exp (2/5*x))) :
    ∃ v : SquareSummable G, avg S (fun s => ‖(action G).delta v s‖^2) = 1 ∧
      ‖v-(action G).step S v‖^2 ≤ exp (-(7/10)*x) := by
  obtain ⟨R,w,hR,hw,hcut,hη,hcard⟩ := cutoff_radius hr hv
  push Not at hn
  obtain ⟨y,hy⟩ := hn
  have hw' : 0 ≤ w := by linarith
  let f := cutoff h hR hw'
  have hsize : ‖f-translate y f‖^2 = 2*‖f‖^2 := by
    refine translated_norm _ (add_nonneg hR hw') (slope_off h hR hw') _ ?_
    exact fun hh => hy (ball_mono (by linarith) hh)
  have hη' : exp (-(7/10)*x) ≤ 1 := exp_le_one_iff.mpr (by linarith [hr.xpos])
  apply (action G).small_drift h (exp_pos _) hη' (f-translate y f)
    (fun z => orthogonal h f z y)
  rw [hsize]
  apply lt_of_le_of_lt (translated_energy h f y (fun s hs => cutoff_edge h hR hw' hw hs))
  have hpos := Vtlean.NonVN.card_pos S R
  have hlow : (ball S R).card*w^2 ≤ ‖f‖^2 := cutoff_lower h hR hw'
  linarith only [hcard,mul_lt_mul_of_pos_right hη hpos,
    mul_le_mul_of_nonneg_left hlow (exp_pos (-(7/10)*x)).le]

end Regular

theorem small_drift (C : ℝ) : SmallDrift.{u} C := by
  intro G _ S x V k h hr hv _ hn
  obtain ⟨v,he,hu⟩ := Regular.small_vector h hr hv hn
  exact ⟨SquareSummable G,inferInstance,inferInstance,inferInstance,Regular.action G,v,he,hu⟩

theorem band_selection (C : ℝ) : BandSelection.{u} C :=
  band_selection_of_small_drift (small_drift _)

end Vtlean.NonVN
