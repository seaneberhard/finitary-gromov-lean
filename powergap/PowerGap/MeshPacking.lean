/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkCoarse
public import PowerGap.ArcMesh
public import PowerGap.Cap
public import PowerGap.SymLaw

/-! The separated centers of a mesh are themselves an alphabet at the original resolution.
A shorter packing theorem can therefore bound their number. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace Sketch

open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq (Rot E)] {S : Type} {s : Finset S} {R : S → Rot E}
  {p q H c : ℕ} {J : E →L[ℝ] E} {b : Finset (Rot E)} {δ : ℝ}

theorem Mesh.pack [Nontrivial E] (mesh : Mesh J ((relatives s R)^q) b)
    (one : 1 ∈ relatives s R)
    (cp : CoveredProducts p (finrank ℝ E) H c)
    (cap : Cap s R (q*p) (2^c) δ)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹) : b.card < H := by
  have sub := pow_subset_pow_left (n := p) (sym_subset one (relatives_inv s R) mesh.subset)
  rw [← pow_mul] at sub
  obtain ⟨B,u,apart,near⟩ := ud.net ((relatives s R)^(q*p))
    (by positivity : 0 ≤ ((p:ℝ)^100)⁻¹)
  have many := cap B u (fun X x Y y n => fine.trans_lt (apart X x Y y n))
  refine cp b (B.image op) le_rfl (card_image_le.trans many) ?_ ?_
  · exact fun U x V y n => (show (1:ℝ)/2000 ≤ 1 by norm_num).trans_lt
      ((mesh.apart U x V y n).trans_le (separation_le U V))
  intro U h
  obtain ⟨V,y,z⟩ := near _ (sub h)
  exact ⟨op V,mem_image_of_mem _ y,z⟩

end Sketch
end BGT.Gap.Power.Rotations
