/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveQuietPair

/-! Pass from separate packing bounds to simultaneous cost bounds on the same alphabet. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

open scoped Pointwise
namespace Gauge
variable (D : Gauge G) {q : ℕ}

/-- A ball cover with centres among the words themselves. -/
def Net (S : Finset G) (η : ℝ) (q : ℕ) : Prop :=
  ∃ T ⊆ S, T.card ≤ 2^q ∧ ∀ x ∈ S, ∃ y ∈ T, D.d x y ≤ η

theorem net_of_packing (hn : 0 ≤ η) (stop : ∀ T ⊆ S, Apart D η T → T.card ≤ 2^q) :
    D.Net S η q := by
  obtain ⟨T,sub,sep,cov⟩ := packing D η hn S
  exact ⟨T,sub,stop T sub sep,cov⟩

theorem coding (net : D.Net S η q) :
    ∃ f : G → Fin (2^q), ∀ x ∈ S, ∀ y ∈ S, f x = f y → D.d x y ≤ 2*η := by
  classical
  obtain ⟨T,_,size,cov⟩ := net
  have bf : Nonempty (↥T ↪ Fin (2^q)) := by
    rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_coe,Fintype.card_fin]
    exact size
  obtain ⟨i⟩ := bf
  have h (x : G) (hx : x ∈ S) : ∃ y : T, D.d x y ≤ η := by
    obtain ⟨y,hy,est⟩ := cov x hx
    exact ⟨⟨y,hy⟩,est⟩
  choose f hit using h
  refine ⟨fun x => if hx : x ∈ S then i (f x hx) else ⟨0,by positivity⟩,?_⟩
  intro x hx y hy eq
  simp only [hx,hy,↓reduceDIte] at eq
  have s := i.injective eq
  refine (D.triangle x (f x hx) y).trans ?_
  rw [D.symm (f x hx) y,two_mul]
  exact add_le_add (hit x hx) (by rw [s];exact hit y hy)

variable [DecidableEq G]

/-- Any dimension-specific packing theorem can supply this hypothesis.
The length p is applied only to the alphabet currently being restricted. -/
def Step (p : ℕ) (η : ℝ) (K q : ℕ) : Prop :=
  ∀ S : Finset G, 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) → D.Net (S^p) η q →
    ∀ W ⊆ S, Apart D (1/2000) W → W.card ≤ 2^K

theorem coarse {p K : ℕ} (step : D.Step p η K q)
    (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S) (fine : D.Net (S^p) η q) :
    ∃ f : G → Fin (2^K), ∀ x ∈ S, ∀ y ∈ S, f x = f y → D.d x y ≤ 1/100 := by
  obtain ⟨f,h⟩ := D.coding (D.net_of_packing (by norm_num) (step S one inv fine))
  refine ⟨f,fun x hx y hy e => (h x hx y hy e).trans ?_⟩
  norm_num

end Gauge
end Phases
end Growth.Sieve
