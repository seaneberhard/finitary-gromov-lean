/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallEnd

/-! Maximum finite packings in a bounded image, including for infinite index sets. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {P₁ : I → Prop} {u₁ : I → G₁} {l₁ : ℕ} {F₁ : Finset I}


structure MaximumNet (P : I → Prop) (f : I → G₁) (ρ : ℝ) (s : Finset I) : Prop where
  good : ∀ i ∈ s, P i
  apart : Rotations.Apart s (fun i j => ‖f i-f j‖) ρ
  maximum : ∀ v : Finset I, (∀ i ∈ v, P i) →
    Rotations.Apart v (fun i j => ‖f i-f j‖) ρ → v.card ≤ s.card

theorem maximum_net (P : I → Prop) (f : I → G₁) (hp : ∃ i, P i)
    (unit : ∀ i, P i → ‖f i‖ ≤ 1) (rp : 0 < ρ) :
    ∃ s : Finset I, s.Nonempty ∧ MaximumNet P f ρ s := by
  classical
  obtain ⟨l,h⟩ := pow_unbounded_of_one_lt ((1+ρ/2)/(ρ/2)) (by norm_num : (1:ℝ)<2)
  have m := (div_lt_iff₀ (by positivity : 0 < ρ/2)).mp h
  let N := 2^(l*finrank ℝ G₁)
  let ok (s : Finset I) := (∀ i ∈ s, P i) ∧ Rotations.Apart s (fun i j => ‖f i-f j‖) ρ
  have bound (s : Finset I) (v : ok s) : s.card ≤ N :=
    ball_count s f (by positivity) m.le (fun i hi => unit _ (v.1 _ hi)) fun i hi j hj ne =>
      le_trans (by linarith : ρ/2+ρ/2 ≤ ρ) (v.2 i hi j hj ne).le
  let C := (range (N+1)).filter fun n => ∃ s : Finset I, ok s ∧ s.card = n
  have keep (s : Finset I) (v : ok s) : s.card ∈ C :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound s v)),s,v,rfl⟩
  obtain ⟨i,u⟩ := hp
  have e : ({i} : Finset I).card ∈ C := keep _ (by simp [ok,Rotations.Apart,u])
  obtain ⟨n,g,b⟩ := exists_max_image C id ⟨_,e⟩
  obtain ⟨s,v,rfl⟩ := (mem_filter.mp g).2
  refine ⟨s,card_pos.mp ((by simp : 0 < ({i} : Finset I).card).trans_le (b _ e)),
    v.1,v.2,?_⟩
  exact fun t r a => b _ (keep t ⟨r,a⟩)

end Front
end BGT.Gap.Power.Rotations
