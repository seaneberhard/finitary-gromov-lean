/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseTree

/-! Finishing a phase and choosing its tests within a common depth budget. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G} {P : Blocks G B} {s : Finset B} {K L z : ℕ}

/-- Displacement after z extra rounds at the root. -/
def pulse : ℕ → ℝ
  | 0 => 1/100
  | n+1 => 64*(pulse n)^2

theorem shrink (z : ℕ) (e : 0 ≤ η) (j : 0 < J) (k : K ≤ H) (a : Apart D η A)
    (large : 2^(full J H) ≤ A.card) (o : Offers P s A K) (count : s.card ≤ 2^h) :
    Failed D η A (stage (h+z)) J H ∨
    ∃ W, Cloud D η A (stage (h+z)) (2*J*H) W ∧ Quiet P s W (pulse z) := by
  classical
  induction z with
  | zero => exact tree e j k a large o count
  | succ n ih =>
    rw [← Nat.add_assoc,stage_succ]
    rcases ih with f|⟨U,u,q⟩
    · exact Or.inl (f.grow (by omega))
    rcases merge e j a large u u q q with f|⟨Z,z,b⟩
    · exact Or.inl f
    rw [union_idempotent] at b
    exact Or.inr ⟨Z,z,b⟩

variable {R : Finset G → Finset G → Prop}

/-- The metric and covering input. All phases use these same hypotheses. -/
structure Window (D : Gauge G) (η : ℝ) (P : Blocks G B) (s : Finset B)
    (S : Finset G) (N h z J K H : ℕ) (R : Finset G → Finset G → Prop) : Prop where
  nn : 0 ≤ η
  pos : 0 < J
  price : K ≤ H
  count : s.card ≤ 2^h
  cover : ∀ A, Reach S N A → Offers P s A K
  finish : ∀ A, Cloud D η S N H A → Quiet P s A (pulse z) → False
  probes : ∀ U, Cloud D η S N H U → ∃ Y : Fin J → U,
    ∀ V, Cloud D η S N H V → (∀ i, ∀ v ∈ V, D.err (Y i) v ≤ 4^N*(2*η)) → R U V

variable {n M : ℕ}

theorem Cloud.outer (u : Cloud D η A l M U) (v : Reach S n A)
    (b : n+l ≤ N) (price : H ≤ M) : Cloud D η S N H U :=
  (show Cloud D η S (n+l) M U from ⟨v.thenDo u.reach,u.sep,u.size⟩).relax price b

theorem Window.next (w : Window D η P s S N h z J K H R)
    (gap : H ≤ M) (fit : n+stage (h+z) ≤ N) (a : Cloud D η S n (full J M) A) :
    ∃ U W, Cloud D η A (stage (h+z)) M U ∧ Cloud D η A (stage (h+z)) M W ∧
      ∀ V, Cloud D η S N H V → Reach W N V → R U V := by
  have c := w.cover A (a.reach.mono (by omega))
  rcases shrink z w.nn w.pos (w.price.trans gap) a.sep a.size c w.count with
    fail|⟨T,u,q⟩
  · obtain ⟨U,u,produce⟩ := fail
    obtain ⟨Y,proof⟩ := w.probes U (u.outer a.reach fit gap)
    obtain ⟨W,v,r⟩ := produce Y
    refine ⟨U,W,u,v,?_⟩
    intro V g depth
    apply proof V g
    intro i y hy
    exact D.persists _ (depth y hy) (by linarith only [w.nn]) (r i)
  · exact False.elim (w.finish T (u.outer a.reach fit (gap.trans (below w.pos M))) q)

end Phases
end Growth.Sieve
