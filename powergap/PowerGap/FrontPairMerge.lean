/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairSmall

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Refine just the second half of a failed pair test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

theorem Tiers.refine_pair [DecidableEq (Rot E)] (g : Tiers a c₁ q e p σ)
    (miss : ¬ Hit c₁ q h p t₀ A) (sub : s ⊆ t₀) (d : r ≤ finrank ℝ E)
    (idx : i*r < n) (tr : Tracks s A B L R (a.δ i))
    (ts : Shrink s t (2^(r*h))) {P : Submodule ℝ E} (dim : finrank ℝ Pᗮ ≤ Q)
    (pos : 0 ≤ η) (fit : 4*η ≤ a.τ i) (u : Preserves t B Z P η)
    (v : Preserves t B Z Pᗮ η) (poor : ¬ RichCorner t B P p (finrank ℝ E*h)) :
    TwinCheap s B q r e h p σ := by
  obtain ⟨lo,hi,cap⟩ := g.upper i idx
  have lim := (a.range i idx).2
  obtain ⟨D,x⟩ := u.letters pos (by linarith)
  obtain ⟨T,y⟩ := v.letters pos (by linarith)
  have lift := tr.restrict_block ts.1 y (by linarith only [lo,fit,cap,pos] : a.δ i+2*η ≤ c₁.δ 0)
  obtain ⟨w,k,z⟩ := lower_panel miss g.big g.lower g.low dim (ts.1.trans sub) ts.2.1 lift
  have small : finrank ℝ Pᗮ ≤ finrank ℝ E := by have := P.finrank_add_finrank_orthogonal; omega
  have count := g.part.trans (g.high.trans d)
  refine ⟨w,raise_cost (add_cost ts k) (toll_cover d small),?_⟩
  exact Gated.attach (Z:=Z) (D:=D) (T:=T) (by exact_mod_cast g.big) g.tiny
    (fun j hj => x j (k.1 hj)) (fun j hj => y j (k.1 hj))
    (by positivity) (by linarith only [hi,pos,fit]) (by linarith only [hi,pos,fit])
    z (by omega) g.part (fun rich => poor (rich.sub k.1))

end

/-! The only remaining operation is a genuine split. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

theorem Tiers.branch (u : Tiers a c₁ q e p σ)
    (miss : ¬ Hit c₁ q h p t₀ A)
    (sub : s ⊆ t₀) (ne : s.Nonempty) (d : r ≤ finrank ℝ E)
    (idx : i*r < n) (tr : Tracks s A B L R (a.δ i))
    (no : Q < finrank ℝ E → ¬ PairForce s B Q r h p (a.τ i)) :
    TwinCheap s B q r e h p σ ∨
    ∃ t, Shrink s t (2^(r*h)) ∧ ∃ b ∈ t, ∃ P : Submodule ℝ E,
      r ≤ finrank ℝ P ∧ r ≤ finrank ℝ Pᗮ ∧ Preserves t B (B b) P (a.τ i) ∧
        Preserves t B (B b) Pᗮ (a.τ i) := by
  by_cases small : finrank ℝ E ≤ Q
  · exact .inl (u.stop miss sub ne d small idx tr)
  by_cases good : Resists s B r h (a.τ i)
  · left
    by_contra hyp
    refine no (lt_of_not_ge small) ⟨good,?_⟩
    intro t ts P dim Z η pos fit x y _
    by_contra poor
    exact hyp (u.refine_pair miss sub d idx tr ts dim pos fit x y poor)
  unfold Resists at good
  push Not at good
  obtain ⟨t,ht,f⟩ := good
  by_cases poor : price t B (1/4000) ≤ 2^(finrank ℝ E*h)
  · obtain ⟨v,g,b⟩ := shrink_cost (R:=B) ht.2.1 (by norm_num : (0:ℝ) ≤ 1/4000) poor
    have pay : r*h+finrank ℝ E*h ≤ toll (finrank ℝ E) r h := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have e₀ := u.part.trans (u.high.trans d)
    have pos : 0 ≤ σ := by linarith only [(u.upper i idx).2.1,(a.range i idx).1]
    exact .inl ⟨v,raise_cost (add_cost ht g) pay,(Controlled.stop u.big
      (show e ≤ finrank ℝ E by omega) pos (Or.inr b)).gated le_rfl⟩
  exact .inr ⟨t,ht,f (lt_of_not_ge poor)⟩

end

/-! Merging two trees keeps the sums of their dimension budgets. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

omit [Finite I] in
theorem TwinCheap.combine {P : Submodule ℝ E} {D : I → Rot P} {T : I → Rot Pᗮ}
    (ts : Shrink s t (2^(r*h))) {M : Rot E}
    (a : Follows t B M P D δ) (b : Follows t B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : r ≤ finrank ℝ P) (y : r ≤ finrank ℝ Pᗮ) (fit : 2*δ+η ≤ ρ)
    (left : TwinCheap t D q r e h p η)
    (right : ∀ v ⊆ t, v.Nonempty → TwinCheap v T q r e h p η) :
    TwinCheap s B q r e h p ρ := by
  obtain ⟨v,u,w⟩ := left
  obtain ⟨z,k,o⟩ := right v u.1 u.2.1
  have f := add_cost (add_cost ts u) k
  rw [toll_fork x y,P.finrank_add_finrank_orthogonal] at f
  have sub := k.1.trans u.1
  exact ⟨z,f,Gated.merge (M:=M) (fun i hi => a i (sub hi))
    (fun i hi => b i (sub hi)) pos (w.sub k.1) o fit⟩

end

end Front
end BGT.Gap.Power.Rotations
