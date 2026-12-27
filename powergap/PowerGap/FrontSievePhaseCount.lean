/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseRepeat

/-! Charge one block, with explicit error, probe, and expression-depth hypotheses. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G} {P : Blocks G B} {s : Finset B} {K z k₀ j m : ℕ}
  {I : Type} [Fintype I] {X : G → Table I} {a b c : ℝ}

/-- Reading the matrices in a cloud. -/
def read (X : G → Table I) (U : Finset G) : U → Table I := fun x => X x.val

def Weakly (X : G → Table I) (b : ℝ) (U V : Finset G) :=
  error (read X U) (read X V) ≤
    (U.card:ℝ)*V.card*(b*Fintype.card I)

def Tight (X : G → Table I) (c : ℝ) (U : Finset G) :=
  ∀ x ∈ U, ∀ y ∈ U,
    pair (X x-X y) (X x-X y) ≤ (27*c)*Fintype.card I

def Local (D : Gauge G) (η : ℝ) (S : Finset G) (N : ℕ)
    (X : G → Table I) (c : ℝ) (m : ℕ) :=
  ∀ U, Reach S N U → Apart D η U → Tight X c U → U.card ≤ m

theorem Local.cloud (v : Local D η S N X c m) (h : Cloud D η S N H U) :
    ShortCell (read X U) (27*c) m := by
  classical
  intro A same
  have sub : A.image Subtype.val ⊆ U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  have tight : Tight X c (A.image Subtype.val) := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact same _ hp _ hq
  have q := v _ (h.reach.sub sub) (h.sep.sub sub) tight
  rw [card_image_of_injective _ Subtype.val_injective] at q
  exact q

/-- Any probe system with the indicated mean square guarantee suffices.
The number of blocks enters the depth, but does not multiply the price. -/
theorem one_block [Nonempty I] [DecidableEq I]
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k₀*a)
    (jk : 0 < j) (scale : (k₀:ℝ) ≤ (j:ℝ)^2*c)
    (cost : 2 * (m * radix k₀ j ^ k₀) < 2^H)
    (eta : 0 ≤ η) (pos : 0 < J) (price : K ≤ H)
    (fit : t*stage (h+z) ≤ N) (count : s.card ≤ 2^h)
    (ortho : ∀ x, Born S N x → Orthogonal (X x))
    (cap : Local D η S N X c m)
    (cover : ∀ U, Reach S N U → Offers P s U K)
    (finish : ∀ U, Reach S N U → Quiet P s U (pulse z) → Tight X c U)
    (probes : ∀ U, Cloud D η S N H U → ∃ Y : Fin J → U,
      ∀ V, Cloud D η S N H V → (∀ i, ∀ v ∈ V, D.err (Y i) v ≤ 4^N*(2*η)) →
       Weakly X b U V)
    (sub : A ⊆ S) (sep : Apart D η A) :
    A.card < 2^((2*J)^(2*t)*H) := by
  have less : m < 2^H := by
    have p : m ≤ m * radix k₀ j ^ k₀ :=
      Nat.le_mul_of_pos_right m (pow_pos (by unfold radix; omega) _)
    omega
  have w : Window D η P s S N h z J K H (Weakly X b) := by
    refine ⟨eta,pos,price,count,cover,?_,probes⟩
    intro V v q
    have r := cap V v.reach v.sep (finish V v.reach q)
    exact (not_le_of_gt less) (v.size.trans r)
  by_contra! large
  obtain ⟨T,p,pairs⟩ := w.list fit sub sep large
  refine no_long_commuters (fun i => ↥(T i)) (fun i => read X (T i))
    (fun i x => ortho _ ((p i).reach _ x.property)) hc ha hb small many budget jk scale
    (fun i => cap.cloud (p i)) ?_ ?_
  · intro i
    rw [Fintype.card_coe]
    exact cost.trans_le (p i).size
  · intro i r u
    rw [Fintype.card_coe,Fintype.card_coe]
    exact pairs i r u

end Phases
end Growth.Sieve
