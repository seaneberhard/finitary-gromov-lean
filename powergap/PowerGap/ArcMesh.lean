/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcLabels
public import PowerGap.JointCluster
public import PowerGap.RotationNets

/-! One representative per cluster of scalar multiples at the coarse scale. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {a₀ b₀ c₀ : Finset (Rot E)}

structure Mesh (J : E →L[ℝ] E) (A B : Finset (Rot E)) : Prop where
  subset : B ⊆ A
  low : ∀ U ∈ B, ∀ V ∈ B, U ≠ V → bias J (U⁻¹*V) < 1/50
  covers : ∀ U ∈ A, ∃ V ∈ B, 1/50 ≤ bias J (V⁻¹*U)

variable [Nontrivial E]

theorem mesh_exists (s : ScalarList J K) (a₀ : Finset (Rot E)) :
    ∃ b₀, Mesh J a₀ b₀ := by
  have sym (U V : Rot E) : bias J (U⁻¹*V) = bias J (V⁻¹*U) := by
    rw [← bias_reverse s,mul_inv_rev,inv_inv]
  have refl (U : Rot E) (_ : U ∈ a₀) : 1/50 ≤ bias J (U⁻¹*U) := by
    simp only [inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  obtain ⟨a,u,w,f⟩ := score_net a₀ (fun U V => bias J (U⁻¹*V)) _ sym refl
  exact ⟨a,u,w,f⟩

omit [Nontrivial E] in
theorem Mesh.nonempty (p : Mesh J a₀ b₀) (h : a₀.Nonempty) : b₀.Nonempty := by
  obtain ⟨x,w⟩ := h
  obtain ⟨y,v,_⟩ := p.covers x w
  exact ⟨y,v⟩

theorem Mesh.apart (p : Mesh J a₀ b₀) : Apart b₀ 1 := by
  intro U u V v n
  by_contra! d
  have k := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at k
  linarith only [k,real_le_bias J (U⁻¹*V),p.low U u V v n]

omit [Nontrivial E] in
theorem Mesh.assign (p : Mesh J a₀ b₀) :
    ∃ f : Rot E → Rot E, ∀ U ∈ a₀, f U ∈ b₀ ∧ 1/100 < bias J ((f U)⁻¹*U) := by
  have w (U : Rot E) : ∃ V, U ∈ a₀ → V ∈ b₀ ∧ 1/100 < bias J (V⁻¹*U) := by
    by_cases u : U ∈ a₀
    · obtain ⟨V,v,g⟩ := p.covers U u
      exact ⟨V,fun _ => ⟨v,(by norm_num : (1:ℝ)/100 < 1/50).trans_le g⟩⟩
    exact ⟨U,fun k => (u k).elim⟩
  exact Classical.axiomOfChoice w

end Sketch
end BGT.Gap.Power.Rotations
