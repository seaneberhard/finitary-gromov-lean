/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFine
public import PowerGap.Embedding

/-! A common approximate intertwining map controls all short products and compressions. -/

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

variable [DecidableEq (Rot E)] [DecidableEq (Rot F)]
  {W : Finset (Rot E)} {G : Finset (Rot F)}

def Admits (L : E →ₗᵢ[ℝ] F) (W : Finset (Rot E)) (G : Finset (Rot F)) (k : ℕ) (δ : ℝ) :=
  ∀ X ∈ W, ∃ U ∈ (symmetric G)^k, Shadows L U X δ

theorem Admits.letter (a : Admits L W G k δ) (d : 0 ≤ δ) (x : X ∈ symmetric W) :
    ∃ U ∈ (symmetric G)^k, Shadows L U X δ := by
  rcases mem_insert.mp x with e|x
  · refine ⟨1,one_mem_pow (mem_insert_self _ _),?_⟩
    intro v
    rw [e]
    change ‖L v-L v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg d (norm_nonneg _)
  rcases mem_union.mp x with m|m
  · exact a _ m
  obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp m
  obtain ⟨U,h,w⟩ := a Y y
  have inv : U⁻¹ ∈ (symmetric G)^k :=
    sym_sub (D:={U}) (singleton_subset_iff.mpr h)
      (mem_insert_of_mem (mem_union_right _
        (Finset.mem_inv.mpr ⟨U,mem_singleton_self _,rfl⟩)))
  exact ⟨U⁻¹,inv,w.symm⟩

theorem Admits.word (a : Admits L W G k δ) (d : 0 ≤ δ) (x : X ∈ (symmetric W)^j) :
    ∃ U ∈ (symmetric G)^(j*k), Shadows L U X (j*δ) := by
  induction j generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    refine ⟨1,one_mem_pow (mem_insert_self _ _),?_⟩
    intro v
    rw [x]
    change ‖L v-L v‖ ≤ _
    simp
  | succ j ih =>
    rw [pow_succ'] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := Finset.mem_mul.mp x
    obtain ⟨U,u,h⟩ := a.letter d y
    obtain ⟨V,v,g⟩ := ih z
    refine ⟨U*V,?_,?_⟩
    · rw [Nat.succ_mul,add_comm,pow_add]
      exact mul_mem_mul u v
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h.mul g

end Front
end BGT.Gap.Power.Rotations
