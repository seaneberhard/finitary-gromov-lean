/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveOneSummand

/-! Retain many separated words that are small on every chosen invariant block. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

open Sample
variable {D : Gauge G} {P : Blocks G B} {s : Finset B} {K z k₀ j m r e : ℕ}
  {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {X : G → Table I} {a b c : ℝ}


/-- The local size cap implies that the tree succeeds in some phase.
No upper bound on the dimension missed by the blocks is needed. -/
theorem silent (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k₀*a)
    (jk : 0 < j) (scale : (k₀:ℝ) ≤ (j:ℝ)^2*c)
    (cost : 2 * (m * radix k₀ j ^ k₀) < 2^H)
    (dyadic : r = 2^e) (dim : (Fintype.card I:ℝ)^2 ≤ 2^r)
    (enough : 128*(r:ℝ)^2 ≤ J*b^2)
    (eta : 0 ≤ η) (pos : 0 < J) (price : K ≤ H)
    (fit : t*stage (h+z) ≤ N) (blocks : s.card ≤ 2^h)
    (frame : ∀ x, Born S N x → Frame (X x))
    (err : ∀ x y, Born S N x → Born S N y → D.err x y ≤ 4^N*(2*η) →
      energy (X x) (X y) ≤ b/2*Fintype.card I)
    (cap : Local D η S N X c m)
    (cover : ∀ U, Reach S N U → Offers P s U K)
    (sub : A ⊆ S) (sep : Apart D η A)
    (large : 2^((2*J)^(2*t)*H) ≤ A.card) :
    ∃ V, Cloud D η S N H V ∧ Quiet P s V (pulse z) := by
  by_contra! no
  have less : m < 2^H := by
    have p : m ≤ m * radix k₀ j ^ k₀ :=
      Nat.le_mul_of_pos_right m (pow_pos (by unfold radix; omega) _)
    omega
  have w : Window D η P s S N h z J K H (Weakly X b) :=
    ⟨eta,pos,price,blocks,cover,fun U c q => no U c q,
      make_tests r dyadic dim hb enough pos frame err⟩
  obtain ⟨T,p,pairs⟩ := w.list fit sub sep large
  refine no_long_commuters (fun i => ↥(T i)) (fun i => read X (T i))
    (fun i x => (frame _ ((p i).reach _ x.property)).rows) hc ha hb small many budget jk scale
    (fun i => cap.cloud (p i)) ?_ ?_
  · intro i
    rw [Fintype.card_coe]
    exact cost.trans_le (p i).size
  · intro i q u
    rw [Fintype.card_coe,Fintype.card_coe]
    exact pairs _ _ u

end Phases
end Growth.Sieve
