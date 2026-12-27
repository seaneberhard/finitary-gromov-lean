/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLineCompare

/-! Using a vanishing twisted trace to recover the common diagonal value. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]


theorem gate_total {f : Fin n → ℝ} (g : Finset (Fin n))
    (cnt : 0 < g.card) (e : ∑ i, f i = 0)
    (u : ∀ i, |(if i ∈ g then b else 0)-f i| ≤ a) :
    |b| ≤ (n:ℝ)*a := by
  have v := (abs_sum_le_sum_abs (fun i => (if i ∈ g then b else 0)-f i) univ).trans
    (sum_le_sum (s:=univ) fun i _ => u i)
  rw [sum_sub_distrib,e,sub_zero,← sum_filter] at v
  have h : univ.filter (fun i => i ∈ g) = g := by ext i; simp
  rw [h,sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  exact (le_mul_of_one_le_left (abs_nonneg b) (by exact_mod_cast cnt : (1:ℝ) ≤ g.card)).trans v

omit [FiniteDimensional ℝ E] in
theorem in_field_space (f : forbidden J K Q = Q) (h : x ∈ Q) (l : LineScalar J K M) :
    M x ∈ Q := by
  suffices w : fieldLine J K x ≤ forbidden J K Q from f ▸ w (l.line x)
  have a : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
  have b : Q.map J.toLinearMap ≤ forbidden J K Q := le_trans le_sup_right le_sup_left
  have c : Q.map K.toLinearMap ≤ forbidden J K Q := le_trans le_sup_left le_sup_right
  have d : Q.map (J*K).toLinearMap ≤ forbidden J K Q := le_trans le_sup_right le_sup_right
  exact fieldLine_le.mpr ⟨a h,b ⟨x,h,rfl⟩,c ⟨x,h,rfl⟩,d ⟨x,h,rfl⟩⟩

end Front
end BGT.Gap.Power.Rotations
