/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermScalar
public import PowerGap.TermBoth
public import PowerGap.Labels

/-! Recording one column controls the restricted relative action of close pairs. -/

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
theorem shadow_columns
    (a : Shadows P.subtypeₗᵢ U L σ) (b : Shadows P.subtypeₗᵢ V N σ)
    (c : ∀ x : P, ‖U (x:E)-V (x:E)‖ ≤ δ*‖x‖) (sp : 0 ≤ σ) (dp : 0 ≤ δ) :
    ud L N ≤ 2*σ+δ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have h := three_distances (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
    (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map,norm_sub_rev (P.subtypeₗᵢ _),
    norm_sub_rev (P.subtypeₗᵢ _)] at h
  exact h.trans ((add_le_add (add_le_add (a v) (c v)) (b v)).trans_eq (by ring))

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

theorem TerminalScalar.labels (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (l : ℕ) :
    ∃ u : I → ℕ, (s.image u).card ≤ 2^((l+3)*finrank ℝ E) ∧
      ∀ i ∈ s, ∀ j ∈ s, u i = u j → ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨v,h⟩ := p.base
  let g := fun i => f i (v:E)
  have n (i) (_ : i ∈ s) : ‖g i‖ ≤ 1 := by
    rw [show g i = f i (v:E) from rfl,(f i).norm_map,Submodule.norm_coe,h]
  obtain ⟨u,num,col⟩ := realization s g ((2:ℝ)^l)⁻¹
  refine ⟨u,num.trans (unit_family_cost s g n l),fun i x j y w t => ?_⟩
  exact shadow_columns (b _ x) (b _ y) (p.column (a _ x _ y) t h
    (close_in_cell (by positivity) col i x j y w)) sp (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
