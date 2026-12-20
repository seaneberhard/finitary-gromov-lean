/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalOrbits

/-! Descent by one scale of almost centrality after paying once for each probe. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}

def Centered (D K : Finset (Rot E)) (δ : ℝ) : Prop :=
  ∀ W ∈ K, ∀ X ∈ D, ce W X ≤ δ

omit [DecidableEq (Rot E)] in
theorem Centered.sub (c : Centered D K δ) (h : T ⊆ K) : Centered D T δ :=
  fun W w => c W (h w)

theorem ProbeCost.pass [Finite I] (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (e : 1 ∈ K) (h : s.Nonempty)
    (eq : relatives s R = D) (sub : orbitLetters D K ⊆ D^r)
    (fit : 25*(r*(p*m))+8*r ≤ l)
    (small : ∀ A ∈ orbitLetters D K, ∀ B ∈ orbitLetters D K, ∀ W ∈ D,
      ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ∃ b, Shrink s b (M^j) ∧ Centered (relatives b R) K δ := by
  subst D
  obtain ⟨i,hi⟩ := h
  have ne : s.Nonempty := ⟨i,hi⟩
  let Y := fun k => (R i)⁻¹*R k
  obtain ⟨P,u,c,test⟩ := pr K e
  obtain ⟨b,sh,v⟩ := shrink_many (t := P) ne
    (fun W k => Y k*W*(Y k)⁻¹)
    (fun W w _ f n => mc.orbits mp (relatives_inv _ _) (rel_one ne) e n
      (fun k hk => rel_pair hi (f hk)) (u w) sub fit small)
  refine ⟨b,⟨sh.1,sh.2.1,sh.2.2.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos c))⟩,?_⟩
  intro W w X x
  obtain ⟨k,hk,l,hl,rfl⟩ := unpack x
  rw [show (R k)⁻¹*R l = (Y k)⁻¹*Y l by unfold Y; group]
  exact test.translates v hk hl W w

end Sketch
end BGT.Gap.Power.Rotations
