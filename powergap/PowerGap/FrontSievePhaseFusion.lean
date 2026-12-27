/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseCompare

/-! Restore the logarithmic size after a successful operation, then square the error. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G} {C W' : Finset G}

def full (J H : ℕ) := 2*J*(2*J*H)

theorem below (j : 0 < J) (H : ℕ) : H ≤ 2*J*H :=
  Nat.le_mul_of_pos_left _ (by positivity)

def Next (A U V W : Finset G) : Prop :=
  ∀ w ∈ W, ∃ z ∈ A, ∃ y ∈ V, ∃ x ∈ U, bracket z (bracket y x) = w

theorem restore (e : 0 ≤ η) (j : 0 < J) (a : Apart D η A)
    (large : 2^(full J H) ≤ A.card)
    (u : Cloud D η A l (2*J*H) U) (v : Cloud D η A l (2*J*H) V) :
    Failed D η A (l+2) J H ∨
    ∃ W, Cloud D η A (l+2) (2*J*H) W ∧ Next A U V W := by
  have init : Cloud D η A (l+1) (2*J*(2*J*H)) A :=
    ⟨(Reach.id A).mono (Nat.zero_le _),a,large⟩
  rcases test_step e j le_rfl (u.relax (below j H) le_rfl) v with f|⟨T,t,s⟩
  · exact Or.inl (f.grow (Nat.le_succ _))
  rcases test_step e j (below j H) t init with f|⟨W,w,q⟩
  · exact Or.inl f
  refine Or.inr ⟨W,w,?_⟩
  intro p hp
  obtain ⟨z,hz,r,hr,rfl⟩ := q p hp
  obtain ⟨y,hy,x,hx,rfl⟩ := s r hr
  exact ⟨z,hz,y,hy,x,hx,rfl⟩

structure Blocks (G B : Type) [Group G] where
  dev : B → G → ℝ
  nn : ∀ i x, 0 ≤ dev i x
  first : ∀ i x y, dev i (bracket x y) ≤ 2 * dev i x
  second : ∀ i x y, dev i (bracket x y) ≤ 2 * dev i y
  square : ∀ i x y, dev i (bracket x y) ≤ 2 * dev i x * dev i y

def Quiet (P : Blocks G B) (s : Finset B) (U : Finset G) (ν : ℝ) :=
  ∀ i ∈ s, ∀ x ∈ U, P.dev i x ≤ ν

variable {P : Blocks G B} {s r : Finset B}

theorem Quiet.relax {μ : ℝ} (u : Quiet P s U ν) (e : ν ≤ μ) : Quiet P s U μ :=
  fun _ hi _ hx => (u _ hi _ hx).trans e

theorem Quiet.combine [DecidableEq B] (u : Quiet P s U ν) (v : Quiet P r V ν)
    (w : Next A U V W) : Quiet P (s ∪ r) W (4*ν) := by
  intro i hi p hp
  obtain ⟨z,_,y,hy,x,hx,rfl⟩ := w p hp
  refine (P.second _ _ _).trans ?_
  rcases mem_union.mp hi with b|b
  · linarith only [P.second i y x, u i b x hx]
  · linarith only [P.first i y x, v i b y hy]

theorem Quiet.squaring (w : Quiet P s W (4*ν))
    (z : Next A W W W') : Quiet P s W' (64*ν^2) := by
  intro i hi p hp
  obtain ⟨a,_,y,hy,x,hx,rfl⟩ := z p hp
  have b := mul_le_mul (w i hi y hy) (w i hi x hx)
    (P.nn i x) ((P.nn i y).trans (w i hi y hy))
  linarith only [P.second i a (bracket y x), P.square i y x, b]

theorem merge [DecidableEq B] (e : 0 ≤ η) (j : 0 < J) (a : Apart D η A)
    (large : 2^(full J H) ≤ A.card)
    (u : Cloud D η A l (2*J*H) U) (v : Cloud D η A l (2*J*H) V)
    (s₁ : Quiet P s U ν) (s₂ : Quiet P r V ν) :
    Failed D η A (l+4) J H ∨
    ∃ W, Cloud D η A (l+4) (2*J*H) W ∧ Quiet P (s ∪ r) W (64*ν^2) := by
  rcases restore e j a large u v with f|⟨T,t,w⟩
  · exact Or.inl (f.grow (by omega))
  rcases restore e j a large t t with f|⟨Z,z,p⟩
  · exact Or.inl f
  exact Or.inr ⟨Z,z,(s₁.combine s₂ w).squaring p⟩

end Phases
end Growth.Sieve
