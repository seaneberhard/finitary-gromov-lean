/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Diameter

/-! The entropy of a pair of orthogonal blocks is at most the sum of their covering entropies, with additive errors in the diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Submodule ℝ E} {ρ σ δ : ℝ} {M : E ≃ₗᵢ[ℝ] E}
  {U : I → (E ≃ₗᵢ[ℝ] E)} {A : I → (P ≃ₗᵢ[ℝ] P)}
  {B : I → (Pᗮ ≃ₗᵢ[ℝ] Pᗮ)} {s : Finset I} {x y : I}

theorem pyth (v : P) (w : Pᗮ) :
    ‖(v:E) + w‖^2 = ‖v‖^2 + ‖w‖^2 := by
  rw [norm_add_sq_real,inner_right_of_mem_orthogonal v.prop w.prop,
    norm_coe,norm_coe,mul_zero,add_zero]

theorem sum_near (p : 0 ≤ σ) {a b : P} {c d : Pᗮ} {v : P} {w : Pᗮ}
    (h : ‖a-b‖ ≤ σ*‖v‖) (k : ‖c-d‖ ≤ σ*‖w‖) :
    ‖((a:E)+c)-((b:E)+d)‖ ≤ σ * ‖(v:E)+w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sub_add_comm,← Submodule.coe_sub,← Submodule.coe_sub,
    pyth,mul_pow,pyth,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (pow_le_pow_left₀ (norm_nonneg _) k 2)

def Follows (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) (M : E ≃ₗᵢ[ℝ] E)
    (P : Submodule ℝ E) (A : I → (P ≃ₗᵢ[ℝ] P)) (δ : ℝ) : Prop :=
  ∀ x ∈ s, ∀ v : P, ‖U x v - M (A x v)‖ ≤ δ*‖v‖

theorem assembled (p : 0 ≤ δ) (a : Follows s U M P A δ)
    (b : Follows s U M Pᗮ B δ) (hx : x ∈ s) (v : P) (w : Pᗮ) :
    ‖U x ((v:E)+w) - M ((A x v:E) + B x w)‖ ≤ 2*δ*‖(v:E)+w‖ := by
  have va : ‖v‖ ≤ ‖(v:E)+w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [pyth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have wa : ‖w‖ ≤ ‖(v:E)+w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [pyth]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [map_add,map_add,add_sub_add_comm,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((a _ hx v).trans (mul_le_mul_of_nonneg_left va p))
    ((b _ hx w).trans (mul_le_mul_of_nonneg_left wa p)))

theorem component_near {X Y : E ≃ₗᵢ[ℝ] E} (h : ‖op X-op Y‖ ≤ σ) (v : E) :
    ‖X v-Y v‖ ≤ σ * ‖v‖ :=
  ((op X-op Y).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

omit [InnerProductSpace ℝ E] in
theorem three_distances (x y u v : E) :
    ‖x-y‖ ≤ ‖x-u‖ + ‖u-v‖ + ‖y-v‖ := by
  have a := norm_add_le (x-u) (u-v)
  have b := norm_add_le (x-v) (v-y)
  rw [sub_add_sub_cancel] at a b
  rw [norm_sub_rev v y] at b
  exact b.trans (add_le_add_left a _)

theorem component_join (p : 0 ≤ δ) (q : 0 ≤ σ)
    (a : Follows s U M P A δ) (b : Follows s U M Pᗮ B δ)
    (hx : x ∈ s) (hy : y ∈ s) (h : ‖op (A x)-op (A y)‖ ≤ σ)
    (k : ‖op (B x)-op (B y)‖ ≤ σ) (v : P) (w : Pᗮ) :
    ‖U x ((v:E)+w)-U y ((v:E)+w)‖ ≤ (σ+4*δ)*‖(v:E)+w‖ := by
  have e : ‖M ((A x v:E)+B x w) - M ((A y v:E)+B y w)‖ ≤ σ * ‖(v:E)+w‖ := by
    rw [← map_sub,M.norm_map]
    exact sum_near q (component_near h v) (component_near k w)
  refine (three_distances _ _ (M ((A x v:E)+B x w)) (M ((A y v:E)+B y w))).trans ?_
  exact (add_le_add (add_le_add (assembled p a b hx v w) e)
    (assembled p a b hy v w)).trans_eq (by ring)

variable [FiniteDimensional ℝ E] [Finite I]

theorem join_cost (p : 0 ≤ δ) (q : 0 ≤ σ) (le : σ + 4*δ ≤ ρ)
    (a : Follows s U M P A δ) (b : Follows s U M Pᗮ B δ) :
    cost s (fun i => op (U i)) ρ ≤
      cost s (fun i => op (A i)) σ * cost s (fun i => op (B i)) σ := by
  apply joint_cost
  intro x hx y hy h k
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (norm_nonneg z))
  have e : (P.orthogonalProjectionOnto z:E) + Pᗮ.orthogonalProjectionOnto z = z :=
    starProjection_add_starProjection_orthogonal (K := P) z
  have f := component_join p q a b hx hy h k (P.orthogonalProjectionOnto z)
    (Pᗮ.orthogonalProjectionOnto z)
  rw [e] at f
  exact f

end BGT.Gap.Power.Rotations
