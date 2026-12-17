/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PathCount
public import PowerGap.Layers

/-! Use the binary filtration inside a single ball. The final subgroup
is a derived term, so it is characteristic and the quotient is soluble. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Subgroup
open scoped Pointwise commutatorElement

open Finset BGT.Layers Length

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {X C : Subgroup G} {m L D i j k : ℕ}

theorem shortAt.layer [X.Normal] (s : Alphabet S) (h : shortAt S m L X)
    (sol : Subgroup.derivedSeries G i ≤ X) (room : L*m ≤ D)
    (cap : (S^D).card < 2^m) :
    Module.Finite ℤ (Layer X) ∧
      ∀ p : ℕ, p.Prime → trivialMod (Subgroup.derivedSeries G (fee m)) X p := by
  obtain ⟨j,_,sz,T,_,ts,e⟩ := h
  let E := symbol '' {x : X | x.val ∈ T}
  have sp : Submodule.span ℤ E = ⊤ := symbol_span e
  have fit : m*j ≤ D := by rw [mul_comm]; exact (Nat.mul_le_mul_right _ (by omega)).trans room
  have b : BGT.Digits.Blocked E m := by
    refine words_blocked s ?_ ((card_le_card (pow_subset_pow_right s.unit fit)).trans_lt cap)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,ts hy,rfl⟩
  obtain ⟨u,lt,F,full⟩ := b.spanning sp
  refine ⟨⟨full ▸ Submodule.fg_span (Set.finite_range F)⟩,?_⟩
  intro p hp g hg y
  let : Fact p.Prime := ⟨hp⟩
  exact reduce_prime (action X) (sol.trans (action_inner X)) full lt.le hg y

def width (m i : ℕ) := 2*m*4^i

theorem width_mono (m : ℕ) (le : i ≤ j) : width m i ≤ width m j := by
  unfold width
  gcongr

theorem width_succ (m i : ℕ) : width m (i+1) = 4*width m i := by
  unfold width
  rw [pow_succ]; ring

structure Thin (S : Finset G) (m D : ℕ) : Prop where
  alphabet : Alphabet S
  top : gen S = ⊤
  pos : 1 ≤ m
  cap : (S^D).card < 2^m

namespace Thin

variable (h : Thin S m D)
include h

theorem relative : (S^D).card < 2^m*S.card :=
  h.cap.trans_le (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr ⟨1,h.alphabet.unit⟩))

theorem derived_eq (i : ℕ) :
    derivedAt (gen S) i = Subgroup.derivedSeries G i := by
  induction i with
  | zero => exact h.top
  | succ i ih => rw [derivedAt,ih,Subgroup.derivedSeries_succ]

theorem early (room : width m i*m+3 ≤ D) :
    shortAt S m (width m i) (Subgroup.derivedSeries G i) := by
  have t := derived_generators h.alphabet h.pos room h.relative
  rwa [h.derived_eq] at t

theorem actions (room : width m i*m+3 ≤ D) :
    Module.Finite ℤ (Layer (Subgroup.derivedSeries G i)) ∧
      ∀ p : ℕ, p.Prime → trivialMod (Subgroup.derivedSeries G (fee m)) (Subgroup.derivedSeries G i) p :=
  shortAt.layer h.alphabet (h.early room) le_rfl (by omega) h.cap

theorem chain (room : width m (fee m+k)*m+3 ≤ D) :
    Path S (Subgroup.derivedSeries G (fee m)) m (width m (fee m+k)) (2^k)
      (Subgroup.derivedSeries G (fee m))
      ⁅Subgroup.derivedSeries G (fee m+k),Subgroup.derivedSeries G (fee m)⁆ := by
  induction k with
  | zero => exact .single inferInstance le_rfl (h.early room) fun _ _ => le_sup_right
  | succ k ih =>
    rw [← Nat.add_assoc,width_succ] at room ⊢
    have sl : width m (fee m+k)*m+3 ≤ D :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right m (by omega)) _).trans room
    rw [pow_succ]
    exact (ih sl).double h.alphabet (Subgroup.derivedSeries_antitone G (Nat.le_add_right _ _))
      (h.early sl) (fun p hp => ((h.actions sl).2 p hp).bound) room h.relative

theorem stationary (room : width m (fee m+k)*m+3 ≤ D)
    (le : C ≤ Subgroup.derivedSeries G (fee m))
    (eq : ∀ p : ℕ, p.Prime → C ≤ stepSubgroup (Subgroup.derivedSeries G (fee m)) C p) :
    C ≤ Subgroup.derivedSeries G (fee m+k+1) := by
  induction k with
  | zero =>
    obtain ⟨_,act⟩ := h.actions room
    exact stationary_layer le act eq
  | succ k ih =>
    have sl : width m (fee m+k)*m+3 ≤ D :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right m (width_mono m (by omega))) _).trans room
    obtain ⟨_,act⟩ := h.actions room
    rw [← Nat.add_assoc] at act ⊢
    exact stationary_layer (ih sl) act eq

/-- One-radius stabilization. No residual hypothesis occurs in this
theorem. Only absolute ball cardinality is used. -/
theorem stabilize (enough : m ≤ 2^k)
    (generators : width m (fee m+k+1)*m+3 ≤ D)
    (products : width m (fee m+k)*2^k ≤ D) :
    Subgroup.derivedSeries G (fee m+k+1+1) = Subgroup.derivedSeries G (fee m+k+1) := by
  have room : width m (fee m+k)*m+3 ≤ D :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right m (width_mono m (Nat.le_succ _))) _).trans generators
  have st (C : Subgroup G) (le : C ≤ Subgroup.derivedSeries G (fee m))
      (eq : ∀ p : ℕ, p.Prime → C ≤ stepSubgroup (Subgroup.derivedSeries G (fee m)) C p) :
      C ≤ Subgroup.derivedSeries G (fee m+k+1+1) := by
    rw [Nat.add_assoc (fee m) k 1] at generators ⊢
    exact h.stationary generators le eq
  have t := (h.chain room).stop h.alphabet st enough products h.cap
  apply le_antisymm (Subgroup.derivedSeries_antitone G (Nat.le_succ _))
  exact (commutator_mono le_rfl (Subgroup.derivedSeries_antitone G (Nat.le_add_right _ _))).trans t

end Thin
end BGT.Gap.Power
