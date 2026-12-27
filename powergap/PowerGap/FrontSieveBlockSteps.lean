/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveGridCount

/-! A sequence of one-step estimates replaces marking many different blocks. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

namespace Motion
variable (F : Motion G I)

open scoped Pointwise
variable [DecidableEq G] {S A : Finset G} {p K M N : ℕ} {η : ℝ}

omit [DecidableEq G] in
theorem sub_distance (s : Finset I) (x y : G) :
    F.distance s x y ≤ F.ambient.d x y := by
  apply F.upper (F.distance_nn _ _ _)
  intro v _
  exact F.attains x y (fun i h => False.elim (h (mem_univ i)))

/-- To cover one restriction coarsely, it suffices to have a fine global
packing bound at the next level. Use a single cover before restricting. -/
theorem next_cover (stable : F.stable s)
    (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S)
    (eta : 0 ≤ η) (step : (F.gauge stable).Step p η K M)
    (stop : ∀ U ⊆ S^p, Apart F.ambient η U → U.card < 2^M) :
    ∃ f : G → Fin (2^K), ∀ x ∈ S, ∀ y ∈ S, f x = f y → F.distance s x y ≤ 1/100 := by
  apply (F.gauge stable).coarse step one inv
  obtain ⟨T,hT,nT,cov⟩ := F.ambient.net_of_packing eta
    (fun U sub sep => (stop U sub sep).le)
  refine ⟨T,hT,nT,?_⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := cov x hx
  exact ⟨y,hy,(F.sub_distance s x y).trans h⟩

def Bounded (η : ℝ) (S : Finset G) (K : ℕ) : Prop :=
  ∀ U ⊆ S, Apart F.ambient η U → U.card < 2^K

variable {u : ℕ} {q : ℕ → ℕ}

/-- Backwards induction permits a different fine packing allowance at each level. -/
theorem backward (top : F.Bounded η (S^((4^N*p)^u)) (q u))
    (step : ∀ i < u, F.Bounded η ((S^((4^N*p)^i))^(4^N*p)) (q (i+1)) →
      F.Bounded η (S^((4^N*p)^i)) (q i)) :
    F.Bounded η S (q 0) := by
  have go (h i : ℕ) (hi : i+h = u) : F.Bounded η (S^((4^N*p)^i)) (q i) := by
    induction h generalizing i with
    | zero => rw [Nat.add_zero] at hi; rw [hi]; exact top
    | succ h ih =>
      apply step i (by omega)
      rw [← pow_mul,← pow_succ]
      exact ih (i+1) (by omega)
  simpa using go u 0 (Nat.zero_add u)

end Motion
end RealBlocks
end Growth.Sieve
