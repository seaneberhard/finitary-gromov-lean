/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLeaves

/-! The split fee is charged once at each internal vertex and freezing costs proportionally to dimension. -/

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

open Submodule
variable {r h i z g : ℕ} {t t₀ : Finset I}
    {a : Schedule n 1 r 0}

def fee (d r h : ℕ) := (3*d-r)*h

theorem freeze_fee (b : r ≤ n) : r*h+n*h ≤ fee n r h := by
  unfold fee
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fork_fee {d e : ℕ} (b : r ≤ d) (c : r ≤ e) :
    r*h + fee d r h + fee e r h = fee (d+e) r h := by
  unfold fee
  rw [← add_mul,← add_mul,show r+(3*d-r)+(3*e-r)=3*(d+e)-r by omega]

theorem raise_cost (u : Shrink s t (2^i)) (b : i ≤ j) : Shrink s t (2^j) :=
  ⟨u.1,u.2.1,u.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b))⟩

theorem add_cost (u : Shrink s t (2^i)) (v : Shrink t t₀ (2^j)) :
    Shrink s t₀ (2^(i+j)) := by
  rw [pow_add]
  exact u.trans v

theorem stay (ne : s.Nonempty) (i : ℕ) : Shrink s s (2^i) :=
  ⟨Subset.rfl,ne,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem freeze [Finite I] [FiniteDimensional ℝ E] (d : r ≤ finrank ℝ E) (pos : 0 ≤ δ)
    (u : Shrink s t (2^(r*h))) (cheap : price t B (1/4000) ≤ 2^(finrank ℝ E*h)) :
    ∃ v, Shrink s v (2^fee (finrank ℝ E) r h) ∧ Leaves v B q r δ := by
  obtain ⟨v,g,e⟩ := shrink_cost (R:=B) u.2.1 (by norm_num : (0:ℝ) ≤ 1/4000) cheap
  exact ⟨v,raise_cost (add_cost u g) (freeze_fee d),Leaves.stop d pos (Or.inr e)⟩

end Front
end BGT.Gap.Power.Rotations
