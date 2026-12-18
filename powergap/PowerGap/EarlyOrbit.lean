/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyWords
public import PowerGap.FlatCover
public import PowerGap.JointCluster

/-! Separate relative products with large trace from scalar clusters before using a polynomial code. -/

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

variable {I F : Type} {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

def ThinFamily (S : Finset I) (R : I → Rot E) (J : E →L[ℝ] E) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → bias J ((R i)⁻¹*R j) ≤ 1/100

structure EarlyOrbit (D : Finset (Rot E)) (J : E →L[ℝ] E) (H Q : ℕ) (V : Rot E) : Prop where
  central : Commute J (op V)
  powers : ∀ j ≤ Q*(2*H), V^j ∈ D

def EarlyFamily (D : Finset (Rot E)) (J : E →L[ℝ] E) (H Q : ℕ)
    (S : Finset I) (R : I → Rot E) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, EarlyOrbit D J H Q ((R i)⁻¹*R j)

omit [FiniteDimensional ℝ E] in
theorem EarlyOrbit.initial (p : EarlyOrbit D J H Q V) (pos : 0 < Q)
    (j : ℕ) (le : j ≤ 2*H) : V^j ∈ D :=
  p.powers _ (le.trans (Nat.le_mul_of_pos_left _ pos))

omit [FiniteDimensional ℝ E] in
theorem EarlyOrbit.mem (p : EarlyOrbit D J H Q V) (pos : 0 < Q)
    (ph : 0 < H) : V ∈ D := by simpa using p.initial pos 1 (by omega : 1 ≤ 2*H)

omit [FiniteDimensional ℝ E] in
theorem EarlyOrbit.lift (p : EarlyOrbit D J H Q V) (b : q ≤ Q)
    (j : ℕ) (le : j ≤ 2*H) : (V^q)^j ∈ D := by
  rw [← pow_mul]
  exact p.powers _ (Nat.mul_le_mul b le)

theorem bias_reverse (s : ScalarList J K) (V : Rot E) : bias J V⁻¹ = bias J V := by
  change ‖rotTrace J V⁻¹‖ = ‖rotTrace J V‖
  rw [rotTrace_inv s,Complex.norm_conj]

variable [Nontrivial E]

omit [Nontrivial E] in
theorem Early.small (b : Early D J ε θ) (v : V ∈ D)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) (lo : bias J V < 1/50) : bias J V ≤ 1/100 := by
  by_contra! h
  nlinarith only [b.upper _ v h,nn,tiny,lo]

theorem EarlyOrbit.kill (p : EarlyOrbit D J H Q V) (s : ScalarList J K)
    (b : Early D J ε θ) (hi : 1/100 < bias J (V^q)) (lo : bias J V ≤ 1/100)
    (ph : 0 < H) (pq : 0 < q) (lim : q ≤ Q)
    (pos : 0 < x) (tr : x ≤ |tau (op V)|)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) (ex : ε^2 ≤ x^2/4)
    (few : 3000*(dR E*ε^2) ≤ r) (space : 1024*r ≤ finrank ℝ E)
    (size : 1024*m ≤ finrank ℝ E)
    (ap : 0 ≤ a) (ah : a ≤ 1) (room : 8/H ≤ a*(x/100)) :
    |angleFilter (2*r) q V| ≤ a^(m*r) :=
  resonance_kill s p.central pq ph pos tr lo
    (b.square (p.initial (pq.trans_le lim) 2 (by omega)) ex)
    (b.flat s nn tiny (by omega) (p.lift lim) hi) nn tiny few space size ap ah room

end Sketch
end BGT.Gap.Power.Rotations
