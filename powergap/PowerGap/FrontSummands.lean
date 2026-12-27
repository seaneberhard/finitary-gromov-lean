/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetection

/-! Covering the small summands jointly after freezing all the others. -/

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

namespace Model
variable (u : Model E) {d f : Finset u.idx}

theorem on_all (sub : ∀ X ∈ C, X ∈ u.act.range)
    (two : ∀ j, j ∈ d ∨ j ∈ f)
    (fixed : ∀ X ∈ C, Motion u.readAt f X (((2:ℝ)^k)⁻¹))
    (short : (m:ℝ)*((2:ℝ)^k)⁻¹ ≤ 1/2000)
    (inside : S ⊆ C^m) (tight : Cluster u.readAt d S (1/2000+1/2000)) :
    Cluster u.readAt univ S (1/2000+1/2000) := by
  intro i _ X x Y y
  rcases two i with h|h
  · exact tight i h X x Y y
  have near : ∀ X ∈ S, ud (u.readAt i X) 1 ≤ 1/2000 :=
    fun _ b => (u.actions.word sub fixed (inside b) i h).trans short
  refine (ud.tri _ 1 _).trans ?_
  rw [ud.symm 1 (u.readAt i Y)]
  exact add_le_add (near X x) (near Y y)

theorem count [FiniteDimensional ℝ E] [Nontrivial E]
    (params : LogParams t n k η) (dim : finrank ℝ E ≤ n)
    (sub : ∀ X ∈ C, X ∈ u.act.range)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (two : ∀ j, j ∈ d ∨ j ∈ f)
    (fixed : ∀ X ∈ C, Motion u.readAt f X (((2:ℝ)^k)⁻¹))
    (short : (m:ℝ)*((2:ℝ)^k)⁻¹ ≤ 1/2000)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (sh : ∀ i ∈ d, Shadow u.readAt i S (1/2000) (2^b)) :
    S.card ≤ 2^(b*d.card+t^16*n) := by
  classical
  obtain ⟨T,shrink,tight⟩ := cluster_many ne sh
  have h := shrink.1.trans inside
  have z := u.cluster_limit params dim sub one sym gap time shrink.2.1 h
    (fun X x Y y diff => sep X (shrink.1 x) Y (shrink.1 y) diff)
    (u.on_all sub two fixed short h tight)
  rw [pow_add,pow_mul]
  exact shrink.2.2.trans (Nat.mul_le_mul_left _ z)

end Model

end Front
end BGT.Gap.Power.Rotations
