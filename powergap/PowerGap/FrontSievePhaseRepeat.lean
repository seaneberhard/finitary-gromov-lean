/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseWindow

/-! Every later witness is generated from the previous failure. Keep all earlier tests. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G} {P : Blocks G B} {s : Finset B} {K L z n : ℕ}
  {R : Finset G → Finset G → Prop}

def payment (J H : ℕ) : ℕ → ℕ
  | 0 => H
  | t+1 => full J (payment J H t)

theorem payment_calc (J H t : ℕ) : payment J H t = (2*J)^(2*t)*H := by
  induction t with
  | zero => simp [payment]
  | succ n ih =>
    rw [payment,ih,full,Nat.mul_succ,pow_add]
    ring

theorem payment_lower (j : 0 < J) (H t : ℕ) : H ≤ payment J H t := by
  rw [payment_calc]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem Window.repeat (w : Window D η P s S N h z J K H R)
    (fit : n+t*stage (h+z) ≤ N) (a : Cloud D η S n (payment J H t) A) :
    ∃ T : Fin t → Finset G, (∀ i, Cloud D η A (t*stage (h+z)) H (T i)) ∧
      ∀ i k, i < k → R (T i) (T k) := by
  induction t generalizing n A with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    rw [payment] at a
    rw [Nat.succ_mul] at fit
    obtain ⟨U,W,u,v,first⟩ := w.next (payment_lower w.pos H t) (by omega) a
    have reach := a.reach.thenDo v.reach
    have g : Cloud D η S (n+stage (h+z)) (payment J H t) W :=
      ⟨reach,v.sep,v.size⟩
    obtain ⟨T,all,pairs⟩ := ih (by omega : n+stage (h+z)+t*stage (h+z) ≤ N) g
    refine ⟨Fin.cons U T,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,Nat.succ_mul]
        exact u.relax (payment_lower w.pos H t) (by omega)
      | succ i =>
        rw [Fin.cons_succ,Nat.succ_mul]
        exact (all i).outer v.reach (by omega) le_rfl
    · intro i k q
      cases k using Fin.cases with
      | zero => exact False.elim ((Fin.not_lt_zero _) q)
      | succ k =>
        rw [Fin.cons_succ]
        cases i using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact first (T k) ((all k).outer reach (by omega) le_rfl)
            ((all k).reach.mono (by omega))
        | succ i =>
          rw [Fin.cons_succ]
          exact pairs _ _ (Fin.succ_lt_succ_iff.mp q)

theorem Window.list (w : Window D η P s S N h z J K H R)
    (fit : t*stage (h+z) ≤ N) (a : A ⊆ S) (sep : Apart D η A)
    (large : 2^((2*J)^(2*t)*H) ≤ A.card) :
    ∃ T : Fin t → Finset G, (∀ i, Cloud D η S N H (T i)) ∧
      ∀ i k, i < k → R (T i) (T k) := by
  rw [← payment_calc] at large
  have start : Cloud D η S 0 (payment J H t) A := ⟨(Reach.id S).sub a,sep,large⟩
  obtain ⟨T,all,pairs⟩ := w.repeat (by omega : 0+t*stage (h+z) ≤ N) start
  exact ⟨T,fun i => (all i).outer start.reach (by omega) le_rfl,pairs⟩

end Phases
end Growth.Sieve
