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

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem commute_powers (left : ∀ j, ∀ V ∈ T^j, Commute J (op V)) (x y : ℕ) :
    ∀ U ∈ (T^x)^y, Commute J (op U) := by
  rw [← pow_mul]
  exact left _

set_option maxHeartbeats 1000000 in
theorem Parameters.count_on (s : Parameters t e i (finrank ℝ E) b)
    (big : 2^k ≤ t) (size : 2^64 ≤ k) (large : 6000003 ≤ Q₀)
    (low : Q₀ ≤ T₀) (high : T₀ ≤ t)
    (le : t^e*Q₀^3000001 ≤ T₀^3000001) (ind : ShorterPacking Q₀ T₀)
    (sym : A₀⁻¹ = A₀) (u : 1 ∈ A₀^2) (v : (A₀^2)⁻¹ = A₀^2) (f : A₀^2 ⊆ D)
    (inside : (A₀^2)^(2^(t^1163900)) ⊆ D) (h : A₀ ⊆ D) (w : 1 ∈ D) (x : D⁻¹ = D)
    (l : ∀ U ∈ D^4, Commute J (op U)) (bad : ¬ HigherStart t (i-3) J (D^4))
    (p : PlaneBounds J K D (D^4) (D^(2^(t^1164280))) P (t^b) (tower t 1164270)⁻¹
      (tower t 1164200)⁻¹ (tower t 1164240)⁻¹ 1 (tower t 1164160)⁻¹
      (invPower (t^3000001) 5) (wordEps (t^1163900)))
    (y : W ∈ A₀) (light : Disc.Light (t^1164000) W)
    (mesh : Mesh J A₀ a₀) (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(1899499-(i+i+i)))*b₀.card := by
  have c : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ D^4 :=
    fun _ m _ n => pow_subset_pow_right w (by decide) (diff x m n)
  have total := p.total (T := A₀^2) (L := D^4) s.budget big size large low high le ind u v f inside
    (one_mem_pow w) c l bad (h y) light mesh.apart
    (fun _ m _ n => diff sym (mesh.subset m) (mesh.subset n)) msh
    (fun _ m _ n => orbit w x (h y) (h (mesh.subset m)) (h (mesh.subset n)) (six s.big))
  rw [← mul_assoc,← pow_add] at total
  exact total.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) s.charge))

set_option maxHeartbeats 1000000 in
theorem Parameters.count (s : Parameters t e i (finrank ℝ E) b)
    (base : Rotations.splitAt e+20 ≤ b)
    (span : Rotations.splitAt e+2*i+220 ≤ e)
    (big : 2^k ≤ t) (size : 2^64 ≤ k) (large : 6000003 ≤ Q₀)
    (low : Q₀ ≤ T₀) (high : T₀ ≤ t)
    (le : t^e*Q₀^3000001 ≤ T₀^3000001) (ind : ShorterPacking Q₀ T₀)
    (one : 1 ∈ A₀) (sym : A₀⁻¹ = A₀) (left : ∀ j, ∀ V ∈ (A₀^2)^j, Commute J (op V))
    (sc : ScalarList J K) (z : GapAt t e i ((A₀^2)^horizon t) J)
    (y : W ∈ A₀) (light : Disc.Light (t^1164000) W)
    (mesh : Mesh J A₀ a₀) (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(1899499-(i+i+i)))*b₀.card := by
  have u : 1 ∈ A₀^2 := one_mem_pow one
  have v := symmetric_powers sym 2
  have f := inclusion u (show 0 < (2:ℕ)^(t^1163900) from Nat.pow_pos (by decide))
  have h := (inclusion one (by decide : 0 < 2)).trans f
  exact Exists.elim (s.envelope base u v left sc z) (fun P p =>
    s.count_on (D := (A₀^2)^(2^(t^1163900))) big size large low high le ind sym u v f
      (Subset.refl _) h (one_mem_pow u) (symmetric_powers v _) (commute_powers left _ 4)
      (no_start s.big span u s.start z) p y light mesh msh)

end Summand

end Sketch
end BGT.Gap.Power.Rotations
