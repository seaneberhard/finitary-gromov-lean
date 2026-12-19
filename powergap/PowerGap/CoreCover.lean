/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreEstimate
public import PowerGap.SymLaw

/-! Record the compression on a common subspace. Both sides of every difference can be estimated since the centered letters include all relative elements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] [Finite I]

theorem CoreGuard.charge (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η ((2:ℝ)^q)⁻¹ H m r)
    (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (base : ∀ i ∈ S, ∀ j ∈ S, 1/100 < bias J ((R i)⁻¹*R j) ∧ NearOn ((R i)⁻¹*R j) 1 (r+r) (3*η)) :
    price S R δ ≤ 2^((q+3)*((160*r)*(160*r))) := by
  rcases eq_empty_or_nonempty S with e|⟨j,hj⟩
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨C,inside,all⟩ := p
  have sub : relatives S R ⊆ C := by
    intro X x
    obtain ⟨⟨i,h⟩,u,rfl⟩ := mem_image.mp x
    exact inside i (mem_product.mp u).1 h (mem_product.mp u).2
  have a : ∀ V ∈ relatives S R, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    intro X x
    obtain ⟨⟨i,h⟩,u,rfl⟩ := mem_image.mp x
    exact base i (mem_product.mp u).1 h (mem_product.mp u).2
  obtain ⟨A,P,g,w,f⟩ := (all.subset sub).common s b z a
  let Z := fun i => (R j)⁻¹*R i
  have y (i : I) (hi : i ∈ S) : Z i ∈ relatives S R :=
    mem_image.mpr ⟨(j,i),mem_product.mpr ⟨hj,hi⟩,rfl⟩
  have y' (i : I) (hi : i ∈ S) : (Z i)⁻¹ ∈ relatives S R := by
    simp only [Z,mul_inv_rev,inv_inv]
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  obtain ⟨u,num,col⟩ := realization S (fun i => compression P (Z i)) ((2:ℝ)^q)⁻¹
  refine cells.bound ⟨u,num.trans ((compression_cost P S Z q).trans ?_),?_⟩
  · gcongr
  intro i hi k hk ne eq
  have g := (core_compression w (f _ (y i hi)) (f _ (y k hk))
    (f _ (y' i hi)) (f _ (y' k hk)) (col i hi k hk ne eq)).trans le
  unfold Z at g
  rwa [map_mul op,map_mul op,← mul_sub,op_left] at g

end Sketch
end BGT.Gap.Power.Rotations
