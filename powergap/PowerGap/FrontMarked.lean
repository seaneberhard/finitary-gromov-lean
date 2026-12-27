/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontConstraint

/-! Only the joint kernel on selected summands needs a cover. Here the kernel is approximate. -/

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

open scoped Classical

def Halt (u : Model E) (c : Finset u.idx) (X : Finset (Rot E)) (k n y : ℕ) :=
  ∀ T ⊆ X, UDSeparated T (invPower n 5) →
    (∀ V ∈ T, Motion u.readAt c V (((2:ℝ)^k)⁻¹)) → T.card ≤ 2^(n*y)

variable {y : ℕ}
namespace Model
variable (u : Model E) {d f : Finset u.idx}

theorem on_marked (sub : ∀ X ∈ C, X ∈ u.act.range)
    (fixed : ∀ X ∈ C, Motion u.readAt f X (((2:ℝ)^k)⁻¹))
    (short : (m:ℝ)*((2:ℝ)^k)⁻¹ ≤ 1/2000)
    (inside : S ⊆ C^m) (tight : Cluster u.readAt d S (1/2000+1/2000)) :
    Cluster u.readAt (d ∪ f) S (1/2000+1/2000) := by
  intro i hi X x Y y
  rcases mem_union.mp hi with h|h
  · exact tight i h X x Y y
  have near : ∀ X ∈ S, ud (u.readAt i X) 1 ≤ 1/2000 :=
    fun _ b => (u.actions.word sub fixed (inside b) i h).trans short
  refine (ud.tri _ 1 _).trans ?_
  rw [ud.symm 1 (u.readAt i Y)]
  exact add_le_add (near X x) (near Y y)

theorem count_marked [FiniteDimensional ℝ E] [Nontrivial E]
    (params : LogParams t n k η) (dim : finrank ℝ E ≤ n)
    (sub : ∀ X ∈ C, X ∈ u.act.range)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (halt : Halt u (d ∪ f) (C^l) k n y)
    (fixed : ∀ X ∈ C, Motion u.readAt f X (((2:ℝ)^k)⁻¹))
    (short : (m:ℝ)*((2:ℝ)^k)⁻¹ ≤ 1/2000)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (sh : ∀ i ∈ d, Shadow u.readAt i S (1/2000) (2^b)) :
    S.card ≤ 2^(b*d.card+(n*y*t^4+t^16*n)) := by
  classical
  obtain ⟨T,shrink,tight⟩ := cluster_many ne sh
  have h := shrink.1.trans inside
  obtain ⟨U,uU,eU,cU⟩ := cluster_transfer u.actions sub one sym params.large params.lower
    params.upper dim params.tiny params.fine gap time shrink.2.1 h
    (fun X x Y y diff => sep X (shrink.1 x) Y (shrink.1 y) diff)
    (u.on_marked sub fixed short h tight)
  have len : (m+m)*2^(t^8) ≤ l := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans time
  have cut := halt U ((uU.trans (filter_subset _ _)).trans (pow_subset_pow_right one len))
    eU (fun _ vu => (mem_filter.mp (uU vu)).2)
  have z := cU.trans (Nat.mul_le_mul (Nat.pow_le_pow_left cut _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (t^16) dim)))
  rw [← pow_mul,← pow_add] at z
  rw [pow_add,pow_mul]
  exact shrink.2.2.trans (Nat.mul_le_mul_left _ z)

end Model

end Front
end BGT.Gap.Power.Rotations
