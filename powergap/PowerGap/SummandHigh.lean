/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandEnvelope
public import PowerGap.SummandTotal

/-! A conjugacy orbit at high dimension, conditional on packing at smaller parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 4000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

set_option maxHeartbeats 1000000 in
theorem Parameters.count (s : Parameters t e i (finrank ℝ E) b)
    (base : Rotations.splitAt e+20 ≤ b)
    (span : Rotations.splitAt e+2*i+220 ≤ e)
    (sharp : 194999+3*i ≤ max 198029 (e+900))
    (big : 2^k ≤ t) (size : 2^64 ≤ k) (large : 600003 ≤ Q₀)
    (low : Q₀ ≤ T₀) (high : T₀ ≤ t)
    (le : t^e*Q₀^300001 ≤ T₀^300001) (ind : ShorterPacking Q₀ T₀)
    (one : 1 ∈ A₀) (sym : A₀⁻¹ = A₀) (left : ∀ j, ∀ V ∈ (A₀^2)^j, Commute J (op V))
    (sc : ScalarList J K) (z : GapAt t e i ((A₀^2)^horizon t) J)
    (y : W ∈ A₀) (light : Disc.Light (t^122400) W)
    (mesh : Mesh J A₀ a₀) (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(194499-(i+i+i)))*b₀.card := by
  let T := A₀^2
  let F := T^(2^(t^120000))
  have u : 1 ∈ T := one_mem_pow one
  have v : T⁻¹ = T := by unfold T; rw [← inv_pow,sym]
  have f : T ⊆ F := inclusion u (pow_pos (by decide) _)
  have h : A₀ ⊆ F := (inclusion one (by decide : 0 < 2)).trans f
  have w : 1 ∈ F := f u
  have x : F⁻¹ = F := by unfold F;rw [← inv_pow,v]
  obtain ⟨P,p⟩ := s.envelope base u v left sc z
  have c : ∀ U ∈ F, ∀ V ∈ F, U⁻¹*V ∈ F^4 :=
    fun _ m _ n => pow_subset_pow_right w (by decide) (diff x m n)
  have l : ∀ U ∈ F^4, Commute J (op U) := by
    unfold F
    rw [← pow_mul]
    exact left _
  have bad := no_start s.big span u s.start z
  have total := p.total s.budget big size large low high le ind u v f (Subset.refl F)
    (one_mem_pow w) c l bad (h y) light mesh.apart
    (fun _ m _ n => diff sym (mesh.subset m) (mesh.subset n)) msh
    (fun _ m _ n => orbit w x (h y) (h (mesh.subset m)) (h (mesh.subset n)) (six s.big))
  rw [← mul_assoc,← pow_add] at total
  exact total.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (s.charge sharp)))

end Summand

end Sketch
end BGT.Gap.Power.Rotations
