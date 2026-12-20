/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PeakCount

/-! For cap dispersion, it suffices to approximate some small scalar multiple of the Gaussian. Neither a prescribed sign nor a prescribed normalization is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {r a ε : ℝ} {g z x y : F}

variable {t k q : ℕ} {big : 6000001 ≤ t} {A : Type} {c : Finset A} {v : A → F}

variable {P : Finset (Rot F)} {f : F → ℝ}

theorem choose_cheap (a : ℝ) (fp : ∀ g, 0 ≤ f g)
    (fi : Integrable f (stdGaussian F)) (small : (∫ g, f g ∂stdGaussian F) ≤ 1/4)
    (le : ∀ i ∈ c, ‖v i‖ ≤ 1) :
    ∃ g, f g ≤ 1 ∧ peakList a c v g ≤ 8*c.card := by
  let m := (c.card:ℝ)+1
  have p : 0 < m := by unfold m; positivity
  let T := fun g => 4*m*f g+peakList a c v g
  have ok : Integrable T (stdGaussian F) :=
    (fi.const_mul (4*m)).add (peakList_integrable _ _ _)
  have low : (∫ g, T g ∂stdGaussian F) < 4*m := by
    unfold T
    rw [integral_add (fi.const_mul _) (peakList_integrable _ _ _),integral_const_mul]
    have e := mul_le_mul_of_nonneg_left small (show 0 ≤ 4*m by positivity)
    unfold m at *
    linarith only [e,peakList_mean a le,Nat.cast_nonneg (α := ℝ) c.card]
  have h : ∃ g, T g < 4*m := by
    by_contra! high
    exact low.not_ge (le_trans (by simp : 4*m ≤ ∫ _g, 4*m ∂stdGaussian F)
      (integral_mono (integrable_const _) ok high))
  obtain ⟨g,l⟩ := h
  unfold T at l
  refine ⟨g,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 4*m by positivity)
    rw [mul_one]
    linarith only [l,peakList_nonneg a c v g]
  · rcases c.eq_empty_or_nonempty with e|e
    · simp [e,peakList]
    have u : (1:ℝ) ≤ c.card := by exact_mod_cast (card_pos.mpr e)
    have z := mul_nonneg (show 0 ≤ 4*m by positivity) (fp g)
    unfold m at l z
    linarith only [l,z,u]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peak_transfer (p : ‖z‖ ≤ 1) (h : testBias t/8 ≤ ⟪y,z⟫)
    (w : ‖y-a • g‖ ≤ testBias t/16) (s : |a| * capHeight t < testBias t/16) :
    capHeight t ≤ |⟪z,g⟫| := by
  have e := (le_abs_self _).trans ((inner_estimate (y-a • g) p).trans w)
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm z g] at e
  by_contra! r
  have v := (le_abs_self (a*⟪z,g⟫)).trans_lt ((abs_mul a _).le.trans_lt
    ((mul_le_mul_of_nonneg_left r.le (abs_nonneg a)).trans_lt s))
  linarith only [h,e,v]

variable [DecidableEq (Rot F)]

def GaussianReach (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (x : F) : Prop :=
  ∃ q, Allowed big k q ∧ ∃ f : F → ℝ, (∀ g, 0 ≤ f g) ∧ Integrable f (stdGaussian F) ∧
    (∫ g, f g ∂stdGaussian F) ≤ 1/4 ∧ ∀ g, f g ≤ 1 →
      ∃ S ∈ P^q, ∃ a : ℝ, ‖S x-a • g‖ ≤ testBias t/16 ∧ |a| * capHeight t < testBias t/16

theorem GaussianReach.disperses (h : GaussianReach big k P x) : Disperses big k P x := by
  obtain ⟨q,r,f,p,i,m,h⟩ := h
  intro A c v le
  obtain ⟨g,e,l⟩ := choose_cheap (capHeight t) p i m le
  obtain ⟨U,b,a,w,s⟩ := h g e
  obtain ⟨d,u,z⟩ := peakList_count big l
  exact ⟨q,r,U,b,d,u,fun j hj x => z j hj (peak_transfer (le j hj) x w s)⟩

end Sketch
end BGT.Gap.Power.Rotations
