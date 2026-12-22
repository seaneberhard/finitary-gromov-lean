/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Design

/-! A counterexample to the proposed strict exponent would give adjusted blocks with all the moment estimates simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E} {q : ℕ}

theorem word_central (j : Central s U J) (v : V ∈ (relatives s U)^q) :
    J*op V = op V*J := by
  induction q generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    rw [v,map_one,mul_one,one_mul]
  | succ q ih =>
    rw [pow_succ] at v
    obtain ⟨X,x,Y,y,rfl⟩ := mem_mul.mp v
    rw [map_mul,← mul_assoc,ih x,mul_assoc,central_rel j y,mul_assoc]

variable [FiniteDimensional ℝ E] [Finite A]

theorem atom_word (a : Ready big i h s U J K) (d : Design law Q q t i h s U J K)
    {x : Mark E} (m : x ∈ law.atoms) :
    x.2 ∈ (relatives s U)^(2*q) := by
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^3155994)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨y,hy⟩ := ne
  have one : 1 ∈ relatives s U :=
    mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩
  obtain ⟨len,w⟩ := mem_marks.mp (d.short m)
  exact pow_subset_pow_right one len w

theorem atom_central (a : Ready big i h s U J K) (d : Design law Q q t i h s U J K)
    {x : Mark E} (m : x ∈ law.atoms) :
    J*op x.2 = op x.2*J ∧ K*op x.2 = op x.2*K :=
  ⟨word_central a.left (atom_word a d m),word_central a.right (atom_word a d m)⟩

def DesignBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K ∧
      ∃ Q ν q, Design ν Q q t i h s B J K

theorem design_block (h : ReadyBlock t) : DesignBlock t := by
  obtain ⟨big,I,F,f,e₁,e₂,e₃,d,i,h,s,B,J,K,r⟩ := h
  exact ⟨big,I,F,f,e₁,e₂,e₃,d,i,h,s,B,J,K,r,design r⟩

theorem from_design (h : ∀ᶠ t : ℕ in atTop, ¬ DesignBlock t) : RotationSaving :=
  from_ready (h.mono fun _ v r => v (design_block r))

universe u

theorem design_obstruction
    (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, DesignBlock t :=
  fun h => bad (gain_of_rotations (from_design h))

end Sketch
end BGT.Gap.Power.Rotations
