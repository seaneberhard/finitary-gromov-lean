/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalThin
public import PowerGap.SymLaw

/-! Relative alphabets shrink monotonically. Conjugating every letter suffices to handle every word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}

theorem rel_pair {i j : I} (x : i ∈ s) (y : j ∈ s) : (R i)⁻¹*R j ∈ relatives s R :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨x,y⟩,rfl⟩

theorem rel_one (h : s.Nonempty) : (1 : Rot E) ∈ relatives s R := by
  obtain ⟨i,u⟩ := h
  simpa using rel_pair (R := R) u u

theorem rel_sub (u : b ⊆ s) : relatives b R ⊆ relatives s R := by
  intro W w
  obtain ⟨i,hi,k,hk,rfl⟩ := unpack w
  exact rel_pair (u hi) (u hk)

def orbitLetters (D K : Finset (Rot E)) :=
  (D ×ˢ K).image fun z => z.1*z.2*z.1⁻¹

theorem orbit_word (u : U ∈ D) (x : X ∈ K^m) : U*X*U⁻¹ ∈ (orbitLetters D K)^m := by
  induction m generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    simp [x]
  | succ m ih =>
    rw [pow_succ] at x
    obtain ⟨A,a,B,v,rfl⟩ := mem_mul.mp x
    rw [pow_succ,show U*(A*B)*U⁻¹ = U*A*U⁻¹*(U*B*U⁻¹) by group]
    exact mul_mem_mul (ih a) (mem_image.mpr ⟨(U,B),mem_product.mpr ⟨u,v⟩,rfl⟩)

theorem orbit_one (d : 1 ∈ D) (e : 1 ∈ K) : (1 : Rot E) ∈ orbitLetters D K :=
  mem_image.mpr ⟨(1,1),mem_product.mpr ⟨d,e⟩,by simp⟩

theorem orbit_sub (sym : D⁻¹ = D) (sub : K ⊆ D^r) :
    orbitLetters D K ⊆ D^(r+2) := by
  intro W w
  obtain ⟨⟨U,V⟩,v,rfl⟩ := mem_image.mp w
  obtain ⟨u,h⟩ := mem_product.mp v
  have u' : U ∈ D^1 := by simpa
  rw [show r+2 = 1+r+1 by omega]
  exact sym_word_mul (sym_word_mul u' (sub h)) (sym_word_inv sym u')

end Sketch
end BGT.Gap.Power.Rotations
