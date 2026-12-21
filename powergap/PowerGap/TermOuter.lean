/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermCentral
public import PowerGap.TermMatch
public import PowerGap.LocalDescent

/-! The complementary motion only has to be small for the first transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem ce_near_unit (U V : Rot E) (h : ud U 1 ≤ δ) : ce U V ≤ δ+δ := by
  have i := ud.tri (U*V) V (V*U)
  have j : ud (U*V) V = ud U 1 := by simpa using ud.right V U 1
  have k : ud V (V*U) = ud U 1 := by simpa using (ud.left V 1 U).trans (ud.symm 1 U)
  rw [j,k] at i
  exact i.trans (add_le_add h h)

theorem MatchWord.gap (p : TerminalScalar D J P ε ρ) (sub : T ⊆ D)
    (a : MatchWord T P L X σ δ) (b : MatchWord T P L Y σ δ) (near : ud X 1 ≤ η)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (room : σ+η ≤ ρ) :
    ce X Y ≤ 6*σ+2*ε+(δ+δ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  have r := p.main_ce (sub u) (sub v) ((ud.tri U X 1).trans
    ((add_le_add x near).trans room)) lim e ep sp (lift_half a.left x) (lift_half b.left y)
  have z := ce_near_unit _ (actionAt Pᗮ Y) a.short
  have ja : Both P X (actionAt P X) (actionAt Pᗮ X) 0 :=
    ⟨half_shadow a.left,half_shadow a.right⟩
  have jb : Both P Y (actionAt P Y) (actionAt Pᗮ Y) 0 :=
    ⟨half_shadow b.left,half_shadow b.right⟩
  have w := (ja.mul jb).distance (jb.mul ja) (by norm_num) r z
  simpa only [ce,add_zero,mul_zero,zero_add] using w

variable [DecidableEq (Rot E)]

theorem outer_gap (p : TerminalScalar D J P ε ρ) (sub : T^k ⊆ D)
    (a : ∀ X ∈ S, MatchWord T P L X σ δ)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (lim : ρ ≤ 1) (e : ε ≤ 1)
    (room : k*σ+η ≤ ρ)
    (price : 6*(k*σ)+2*ε+(k*δ+k*δ) ≤ τ) :
    CentralGap S k η τ :=
  fun _ x h _ y => ((match_words a k _ x).gap p sub
    (match_words a k _ y) h (by positivity) ep lim e room).trans price

end Sketch
end BGT.Gap.Power.Rotations
