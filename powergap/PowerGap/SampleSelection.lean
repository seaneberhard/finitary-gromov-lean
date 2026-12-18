/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreEstimate

/-! A common batch has a heavy fibre with a squared mean larger by a fixed multiple of the original squared scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {r : ℝ} {n : ℕ} {x : B → V}

variable {J : Type} {s : Finset B} {c : Finset J}
  {g : Batch A n → B → J} {z : J → V}

structure Records (p : Pool A) (T : A → V →L[ℝ] V) (x : B → V)
    (g : Batch A n → B → J) (z : J → V) (r : ℝ) (c : Finset J) (s : Finset B) : Prop where
  iso : Preserves p T
  pos : 0 < r
  small : 2048*r ≤ 1
  steps : 0 < n
  size : ∀ i ∈ s, ‖x i‖^2 ≤ 4*r
  drift : ∀ i ∈ s, ‖(p.avg T) (x i)‖^2 ≤ 16*r^2
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖x i-x j‖^2
  fit : ∀ i ∈ s, (p.batch n).avg
    (fun b => ‖acc (subtractMean p T) n b (x i)-z (g b i)‖^2) ≤ n*r/32
  code : ∀ b ∈ (p.batch n).supp, ∀ i ∈ s, g b i ∈ c

omit [FiniteDimensional ℝ V] in
theorem Records.restrict (h : Records p T x g z r c s) {a : Finset B} (ha : a ⊆ s) :
    Records p T x g z r c a where
  iso := h.iso
  pos := h.pos
  small := h.small
  steps := h.steps
  size _ hi := h.size _ (ha hi)
  drift _ hi := h.drift _ (ha hi)
  sep _ hi _ hj := h.sep _ (ha hi) _ (ha hj)
  fit _ hi := h.fit _ (ha hi)
  code _ hb _ hi := h.code _ hb _ (ha hi)

theorem Records.step (h : Records p T x g z r c s) (hs : s.Nonempty) (many : 3 ≤ s.card) :
    ∃ a : Finset B, ∃ ha : a.Nonempty, a ⊆ s ∧ s.card ≤ (100000000*c.card)*a.card ∧
      ‖(Pool.uniform hs).avg x‖^2+r/4000000 < ‖(Pool.uniform ha).avg x‖^2 := by
  classical
  let q := Pool.uniform hs
  let P := 80000*(n:ℝ)
  have hn := h.steps
  have hp : 0 < P := by unfold P; positivity
  let F := fun b i => score P (q.avg x) (acc (subtractMean p T) n b) (x i) (z (g b i))
  have bound : ∀ i ∈ q.supp, floorScore P n r (q.avg x) (x i) ≤
      (p.batch n).avg (fun b => F b i) := by
    intro i hi
    apply h.iso.floor _ _ _ hp.le _ _ (h.fit _ hi)
    · have a := q.sub_size x h.size hi
      linarith only [a]
    · have a := q.sub_size (fun j => (p.avg T) (x j)) h.drift hi
      rw [map_sub]
      have b : q.avg (fun j => (p.avg T) (x j)) = (p.avg T) (q.avg x) :=
        q.lin (p.avg T).toLinearMap x
      rw [b] at a
      linarith only [a,mul_le_mul_of_nonneg_right h.small h.pos.le]
  have total := (floor_total q x h.pos hn (Pool.spread hs many h.pos h.sep)).trans_le (q.mono bound)
  rw [← (p.batch n).swap q F] at total
  obtain ⟨b,hb,good⟩ := (p.batch n).witness total
  exact gain_fibre (L := acc (subtractMean p T) n b) (z := z) (v := q.avg x)
    hs (h.code _ hb) h.pos hp h.size good

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
