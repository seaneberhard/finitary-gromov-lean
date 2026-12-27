/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRoot

/-! A separated cover forces all pairs of nearby words to be much closer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

def Narrow (C : Finset (Rot E)) (l : ℕ) (η : ℝ) : Prop :=
  ∀ X ∈ C^l, ∀ Y ∈ C^l, ud X Y ≤ 1/4000 → ud X Y ≤ η

theorem Narrow.sub (h : Narrow C l η) (sub : S^k ⊆ C^l) :
    Narrow S k η := fun X x Y y => h X (sub x) Y (sub y)

theorem Narrow.gap (h : Narrow C l η) (one : 1 ∈ C)
    (small : δ ≤ 1/4000) (tiny : 2*η ≤ ε) :
    CentralGap C l δ ε := by
  intro X x d Y _
  have hx := h X x 1 (one_mem_pow one) (d.trans small)
  unfold ce
  have u := ud.right Y X 1
  have v := ud.left Y 1 X
  rw [one_mul] at u
  rw [mul_one,ud.symm 1 X] at v
  refine (ud.tri _ Y _).trans ?_
  rw [u,v]
  linarith only [hx,tiny]

theorem Narrow.pay (h : Narrow C l η) (close : δ+δ ≤ 1/4000)
    (tiny : η ≤ ε) (m : ℕ) :
    FineCells (C^l) ε δ (2^m) := by
  intro D sub sep X x a
  have upper : D ⊆ {X} := by
    intro Y y
    apply mem_singleton.mpr
    by_contra diff
    exact (sep _ y _ x diff).not_ge ((h _ (sub y) _ (sub x) ((a Y y).trans close)).trans tiny)
  exact (card_le_card upper).trans (by rw [card_singleton]; exact Nat.one_le_iff_ne_zero.mpr (by positivity))

omit [DecidableEq (Rot E)] in
theorem near_centers {M N : E →L[ℝ] E}
    (apart : M ≠ N → 1/1000 < ‖M-N‖)
    (x : ‖op X-M‖ ≤ η) (y : ‖op Y-N‖ ≤ η)
    (cut : ud X Y + 2*η ≤ 1/1000) : ud X Y ≤ 2*η := by
  have mx := norm_sub_rev M (op X)
  have ny := norm_sub_rev N (op Y)
  have e : M=N := by
    by_contra diff
    have a := three_distances M N (op X) (op Y)
    unfold ud at cut
    linarith only [apart diff,x,y,mx,ny,cut,a]
  subst N
  unfold ud
  have u := norm_sub_le_norm_sub_add_norm_sub (op X) M (op Y)
  linarith only [u,x,y,ny]

end Front
end BGT.Gap.Power.Rotations
