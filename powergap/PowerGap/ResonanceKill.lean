/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EigenCluster
public import PowerGap.AngleSeparation

/-! A large power of an otherwise separated rotation forces exponential decay in the filter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable [Nontrivial E] {x a : ℝ} {q m r : ℕ}

theorem resonance_kill (s : ScalarList J K) (c : Commute J (op V))
    (p : 0 < q) (hp : 0 < H) (pos : 0 < x) (tr : x ≤ |tau (op V)|)
    (low : bias J V ≤ 1/100)
    (square : bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ x^2/4)
    (f : FlatPowers J (V^q) (2*H) ε) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r)
    (space : 1024*r ≤ finrank ℝ E) (size : 1024*m ≤ finrank ℝ E)
    (lo : 0 ≤ a) (hi : a ≤ 1) (room : 8/H ≤ a*(x/100)) :
    |angleFilter (2*r) q V| ≤ a^(m*r) := by
  have d : Commute J (op (V^q)) := by rw [map_pow]; exact c.pow_right q
  obtain ⟨u,X,h⟩ := flat_mean s d f hp nn tiny
  let bad := badVectors (angleBasis V) X
  have cnt : bad.card ≤ r := by exact_mod_cast (flat_bad h (angleBasis V)).trans few
  refine filter_kill (by rw [Fintype.card_fin]; omega) (angleValues_unit V) p
    (by positivity : 0 < x/100) lo hi bad (by omega) ?_ ?_
  · intro i good j better
    have e := cosine_cluster q h i good
    have g := cosine_cluster q h j better
    rw [abs_le] at e g
    apply le_trans _ room
    rw [show (8:ℝ)/H = 4/H+4/H by ring,abs_le]
    constructor <;> linarith only [e,g]
  intro i
  have b := angles_apart s pos tr low square (angleValues V i)
  simp_rw [abs_sub_comm (angleValues V i)]
  omega

end Sketch
end BGT.Gap.Power.Rotations
