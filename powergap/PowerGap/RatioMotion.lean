/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOverlap
public import PowerGap.Wave

/-! The overlap estimate applies to local cocycles and to the distance between adjacent waves. Its cost is quadratic in the short thickening radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

namespace Overlap
variable (h : Overlap S r P)
include h

theorem power_le {q : G → ℝ} (zero : q 1 = 0)
    (bd : ∀ x ∈ S, q x ≤ C)
    (step : ∀ x ∈ P.dom, ∀ y ∈ S, q (x*y) ≤ q x + q y + δ)
    (hx : x ∈ P.dom) : q x ≤ (r:ℝ)*(C+δ) := by
  have aux (j : ℕ) (le : j ≤ r) {z : G} (hz : z ∈ S^j) : q z ≤ (j:ℝ)*(C+δ) := by
    induction j generalizing z with
    | zero =>
      rw [pow_zero,Finset.mem_one] at hz
      simp [hz,zero]
    | succ j ih =>
      rw [pow_succ] at hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
      have y : a ∈ P.dom := by rw [h.dom]; exact h.letters.pad ha (by omega)
      rw [Nat.cast_succ]
      linarith only [step a y b hb,bd b hb,ih (by omega) ha]
  exact aux r le_rfl (h.dom ▸ hx)

theorem compare {q F : G → ℝ} (nn : ∀ y ∈ P.dom, 0 ≤ F y)
    (dif : ∀ x ∈ S, ∀ y ∈ P.dom, y*x ∈ P.dom →
      q x ≤ √(F y) + √(F (y*x)) + δ)
    {x : G} (hx : x ∈ S) : q x ≤ √(32*P.avg F) + δ := by
  obtain ⟨y,hy,hey,hy',hey'⟩ := h.pair nn hx
  apply (dif _ hx _ hy hey).trans
  apply add_le_add_left
  apply Real.le_sqrt_of_sq_le
  linarith only [Real.sq_sqrt (nn y hy), Real.sq_sqrt (nn (y*x) hey),
    sq_nonneg (√(F y)-√(F (y*x))), hy',hey']

theorem motion (O : Motion P.dom ι N) (hx : x ∈ P.dom) :
    O.q x^2 ≤ (r:ℝ)^2*32*P.avg (fun y => O.q y^2) := by
  let f := fun y => O.q y^2
  have o (a : G) (ha : a ∈ P.dom) := in_power O.unit ha O.pos
  have z : O.q 1 = 0 := by simp [Motion.q,O.zero]
  have base (s : G) (hs : s ∈ S) : O.q s ≤ √(32*P.avg f) := by
    obtain ⟨y,hy,hey,u,v⟩ := h.pair (fun y _ => sq_nonneg (O.q y)) hs
    have b := len_sub (O.b (y*s)) (O.b y)
    rw [O.change (o _ hy) (o _ (h.sub hs)),O.isometry] at b
    apply Real.le_sqrt_of_sq_le
    refine (pow_le_pow_left₀ (len_nn _) b 2).trans ?_
    unfold f
    change (O.q (y*s)+O.q y)^2 ≤ _
    linarith only [u,v,sq_nonneg (O.q y-O.q (y*s))]
  have small := h.power_le (δ := 0) z base
    (fun a ha b hb => by rw [add_zero]; exact O.subadd (o _ ha) (o _ (h.sub hb))) hx
  rw [add_zero] at small
  have p : 0 ≤ P.avg f := P.ge (fun _ _ => sq_nonneg _)
  apply (pow_le_pow_left₀ (len_nn _) small 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 32*P.avg f),mul_assoc]

end Overlap

end BGT.Gap.Power.Ratio
