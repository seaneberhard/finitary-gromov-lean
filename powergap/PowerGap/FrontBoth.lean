/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResists

/-! Performing the two descents in sequence on the same original labels. -/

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
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

omit [Finite I] in
theorem Closed.combine {P : Submodule ℝ E} {D : I → Rot P} {T : I → Rot Pᗮ}
    (ts : Shrink s t (2^(r*h))) {M : Rot E}
    (a : Follows t B M P D δ) (b : Follows t B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : r ≤ finrank ℝ P) (y : r ≤ finrank ℝ Pᗮ) (fit : 2*δ+η ≤ ρ)
    (left : Closed t D q r h η)
    (right : ∀ v ⊆ t, v.Nonempty → Closed v T q r h η) :
    Closed s B q r h ρ := by
  obtain ⟨v,u,w⟩ := left
  obtain ⟨z,k,o⟩ := right v u.1 u.2.1
  have f := add_cost (add_cost ts u) k
  rw [fork_fee x y,P.finrank_add_finrank_orthogonal] at f
  have sub := k.1.trans u.1
  exact ⟨z,f,Leaves.merge (M:=M) (fun i hi => a i (sub hi))
    (fun i hi => b i (sub hi)) pos (w.sub k.1) o fit⟩

def Obstruction (a : Schedule n 1 r 0) (t₀ : Finset I) (A : I → Rot F)
    (i : ℕ) (s : Finset I) (B : I → Rot E) : Prop :=
  s ⊆ t₀ ∧ s.Nonempty ∧ r ≤ finrank ℝ E ∧ finrank ℝ E+i*r ≤ n ∧
    ∃ L R : E →ₗᵢ[ℝ] F, Tracks s A B L R (a.δ i)

omit [Finite I] [FiniteDimensional ℝ E] in
theorem Obstruction.child {P : Submodule ℝ E} {D : I → Rot P} {M : Rot E}
    (u : Obstruction a t₀ A i s B) (ts : t ⊆ s) (ne : t.Nonempty)
    (b : r ≤ finrank ℝ P) (d : finrank ℝ P+r ≤ finrank ℝ E)
    (f : Follows t B M P D (2*a.τ i)) :
    Obstruction a t₀ A (i+1) t D := by
  obtain ⟨sub,_,_,w,L,R,tr⟩ := u
  have p := a.rp
  have next : finrank ℝ P+(i+1)*r ≤ n := by rw [Nat.succ_mul]; omega
  exact ⟨ts.trans sub,ne,b,next,_,_,tr.restrict_block ts f (a.error _ (by omega))⟩

end Front
end BGT.Gap.Power.Rotations
