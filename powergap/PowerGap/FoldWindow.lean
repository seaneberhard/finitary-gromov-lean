/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldUpgrade

/-! Turning a local record into the accuracy needed for commutator tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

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
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] {B A t : ℕ}

def Window (C : Finset (Rot E)) (l : ℕ) (ρ σ : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}, s.Nonempty →
    (∀ i ∈ s, R i ∈ C^l) → Tight s R ρ → ∃ b, Shrink s b N ∧ Tight b R σ

theorem Window.mesh (localize : Window C l ρ σ N)
    (mesh : UDMesh D T δ) (small : 2*δ ≤ ρ) (inside : D ⊆ C^l)
    (ne : s.Nonempty) (mem : ∀ i ∈ s, R i ∈ D) :
    ∃ b, Shrink s b (T.card*N) ∧ Tight b R σ := by
  obtain ⟨v,h,U,_,f⟩ := large_record ne (p := fun i U => ud (R i) U ≤ δ)
    (fun i hi => mesh _ (mem i hi))
  have tight : Tight v R ρ := by
    intro i hi j hj
    exact (ud.tri _ U _).trans ((add_le_add (f i hi) ((ud.symm U _).trans_le (f j hj))).trans
      ((two_mul δ).symm.trans_le small))
  obtain ⟨b,u,t⟩ := localize h.2.1 (fun i x => inside (mem i (h.1 x))) tight
  exact ⟨b,h.trans u,t⟩

theorem Window.tests (localize : Window C l ρ σ N)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (len : 4*(r*p+1) ≤ l) (near : (p:ℝ)*δ ≤ ρ)
    (d : relatives s R ⊆ C) (sub : D ⊆ (relatives s R)^r)
    (weak : Centered (relatives s R) D δ)
    (Y : Rot E) (y : Y ∈ D^p) (v : Finset I) (vs : v ⊆ s) (ne : v.Nonempty) :
    ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅R i,Y⁆) σ := by
  obtain ⟨z,hz⟩ := ne
  have lenY : Y ∈ C^(r*p+1) :=
    pow_subset_pow_right one (Nat.le_succ (r*p))
      (pow_subset_pow_left d (word_charge sub y))
  let Z := fun i => (R z)⁻¹*R i
  have into (i) (x : i ∈ v) : ⁅Z i,Y⁆ ∈ C^l := by
    have h : Z i ∈ C^1 := by rw [pow_one]; exact d (rel_pair (vs hz) (vs x))
    exact pow_subset_pow_right one len
      (bracket_charge sym (pow_subset_pow_right one (by omega : 1 ≤ r*p+1) h) lenY)
  have eq (i j) : ud ⁅Z i,Y⁆ ⁅Z j,Y⁆ = ud ⁅R i,Y⁆ ⁅R j,Y⁆ := by
    rw [ud.probe,ud.probe]
    unfold Z
    group
  have tight : Tight v (fun i => ⁅Z i,Y⁆) ρ := by
    intro i x j w
    rw [eq, ud.probe]
    exact (word_error (rep := MonoidHom.id (Rot E)) (X := (R i)⁻¹*R j)
      (fun U u => weak _ u _ (rel_pair (vs x) (vs w))) y).trans near
  obtain ⟨b,h,c⟩ := localize ⟨z,hz⟩ into tight
  exact ⟨b,h,fun i x j w => (eq i j).symm.trans_le (c i x j w)⟩

end ShortProbes
end BGT.Gap.Power.Rotations
