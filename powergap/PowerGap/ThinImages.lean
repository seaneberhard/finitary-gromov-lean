/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SquareFilter
public import PowerGap.FixedImages

/-! The square filter bounds a thin family near an almost fixed subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 1200000
variable {t e d f i L : ℕ} {big : 600001 ≤ t}
variable [Nontrivial E]

open TensorProduct Submodule

theorem SafeFamily.fixed_count {b₀ : ℕ} (vl : 22970 ≤ b₀) (vh : b₀ ≤ 34215) (p : SafeFamily t D J S R) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (thin : ThinFamily S R J)
    {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {P : Submodule ℝ (E ⊗[ℝ] E)}
    (cut : ‖Y*Pᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ P ≤ finrank ℝ E*t^(300207-2*b₀))
    (moved : ∀ i ∈ S, ‖Y (point (R i))-point (R i)‖ ≤ openingLimit t) :
    S.card ≤ 2^(finrank ℝ E*t^((254305-2*b₀)+4)) := by
  obtain ⟨Q,r,v,unit,h⟩ := fixed_images (v := fun i => point (R i)) cut
    (fun _ _ => point_unit _) (openingLimit_tiny big) moved
  have lim : 2*t^162150 ≤ finrank ℝ E :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 1024)).trans (scale.room big)
  have deg := sieve_degree_budget big (i := 1) (m := 166000)
    (show 2 ≤ t^1 by rw [pow_one]; omega)
    (show ({2}:Finset ℕ).card ≤ t^1 by rw [pow_one,card_singleton]; omega)
    (by decide) (finrank ℝ E)
  refine filter_card (i := 22960) (j := 254305-2*b₀) big finrank_pos scale.max (r.trans rank)
    (by omega : 2+166000 ≤ 254305-2*b₀) (by omega) (by omega) (by omega) S R v unit
    (fun _ hq => by simp only [mem_singleton] at hq; omega)
    (fun _ hq => by simp only [mem_singleton] at hq; omega) lim deg ?_
  intro x hx y hy ne
  have w := h x hx y hy
  rw [point,point,frame_pair] at w
  rcases lt_or_ge (openingLimit t) |tau (op ((R x)⁻¹*R y))| with hi|lo
  · exact Or.inr ⟨2,mem_singleton_self _,SafePair.square_filter (p x hx y hy) big scale s b
      (thin x hx y hy ne) hi (by omega)⟩
  exact Or.inl (w.trans ((add_le_add lo le_rfl).trans (square_filter_room big)))

end Sketch
end BGT.Gap.Power.Rotations
