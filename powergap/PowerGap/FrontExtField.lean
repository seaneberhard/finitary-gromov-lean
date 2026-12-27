/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExtFixed

/-! Closure of nested exceptional spaces under the scalar operators. -/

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
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


omit [FiniteDimensional ℝ E] in
theorem field_closed : forbidden J K P = P ↔
    (∀ x ∈ P, J x ∈ P) ∧ (∀ x ∈ P, K x ∈ P) := by
  constructor
  · intro eq
    have l : P.map J.toLinearMap ≤ P :=
      (show P.map J.toLinearMap ≤ forbidden J K P from le_trans le_sup_right le_sup_left).trans eq.le
    have r : P.map K.toLinearMap ≤ P :=
      (show P.map K.toLinearMap ≤ forbidden J K P from le_trans le_sup_left le_sup_right).trans eq.le
    exact ⟨fun _ hx => l ⟨_,hx,rfl⟩,fun _ hx => r ⟨_,hx,rfl⟩⟩
  rintro ⟨l,r⟩
  refine le_antisymm (sup_le (sup_le le_rfl ?_) (sup_le ?_ ?_)) (le_trans le_sup_left le_sup_left)
  · rintro _ ⟨x,hx,rfl⟩
    exact l x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact r x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact l _ (r x hx)

theorem extra_field (s : ScalarList J K) (f : forbidden J K P = P)
    (g : forbidden J K C = C) : forbidden J K (extra P C) = extra P C := by
  obtain ⟨j,k,_⟩ := field_skew s
  obtain ⟨l,r⟩ := field_closed.mp f
  obtain ⟨l',r'⟩ := field_closed.mp g
  exact field_closed.mpr
    ⟨fun x hx => ⟨skew_preserves_orthogonal j l hx.1,l' x hx.2⟩,
     fun x hx => ⟨skew_preserves_orthogonal k r hx.1,r' x hx.2⟩⟩

theorem merge_field (s : ScalarList J K) (f : forbidden J K P = P)
    (g : forbidden J K C = C) : forbidden J K (mergeSpace P C) = mergeSpace P C := by
  obtain ⟨l,r⟩ := field_closed.mp f
  obtain ⟨a,b⟩ := field_closed.mp (extra_field s f g)
  refine field_closed.mpr ⟨?_,?_⟩
  all_goals
    intro x hx
    obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
  · exact Submodule.add_mem_sup (l _ hv) (a _ hy)
  · exact Submodule.add_mem_sup (r _ hv) (b _ hy)


end Front
end BGT.Gap.Power.Rotations
