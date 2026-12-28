/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietPath
public import PowerGap.FrontGate

/-! Conditional covers are compatible with the orthogonal direct sum. -/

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

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}
open scoped Classical
variable {J : m.idx → Prop}
open Submodule
variable [FiniteDimensional ℝ E] {V : Submodule ℝ E}

variable {a : Model V} {c : Model Vᗮ} {f : I → a.Letters} {g : I → c.Letters}
    {J J' : a.idx → Prop} {H H' : c.idx → Prop}

theorem QuietLink.both (left : QuietLink s a f P b J J')
    (right : QuietLink s c g P b' H H') :
    QuietLink s (a.combine c) (fun i => a.union c (f i) (g i))
      P (b+b') (Sum.elim J H) (Sum.elim J' H') := by
  intro K _ u Y words motion
  have cost₁ := left u (fun i => a.leftPart c (Y i))
    (fun i hi => (words i hi).push (a.leftPart c) rfl (fun _ _ _ => rfl))
    (fun j hj => motion (.inl j) hj)
  have cost₂ := right u (fun i => a.rightPart c (Y i))
    (fun i hi => (words i hi).push (a.rightPart c) rfl (fun _ _ _ => rfl))
    (fun j hj => motion (.inr j) hj)
  rw [pow_add]
  refine le_trans ?_ (Nat.mul_le_mul cost₁ cost₂)
  apply joint_cost
  intro i _ j _ e₁ e₂
  exact pair_bound e₁ e₂

theorem QuietPath.both (left : QuietPath s a f P b k J J')
    (right : QuietPath s c g P b' k H H') :
    QuietPath s (a.combine c) (fun i => a.union c (f i) (g i))
      P (b+b') k (Sum.elim J H) (Sum.elim J' H') := by
  induction k generalizing J H with
  | zero =>
    erw [path_start] at left right ⊢
    exact left.both right
  | succ k ih =>
    erw [path_step] at left right ⊢
    obtain ⟨A,x,y⟩ := left
    obtain ⟨B,u,v⟩ := right
    exact ⟨_,x.both u,ih y v⟩

theorem QuietPath.join (left : QuietPath s a f P b k (Flag s a f q) (fun _ => True))
    (right : QuietPath s c g P b' k (Flag s c g q) (fun _ => True)) :
    QuietPath s (a.combine c) (fun i => a.union c (f i) (g i))
      P (b+b') k (Flag s _ (fun i => a.union c (f i) (g i)) q) (fun _ => True) := by
  have h := (left.both right)
  have w : Sum.elim (fun _ : a.idx => True) (fun _ : c.idx => True) = fun _ => True := by
    funext j
    cases j <;> rfl
  rw [w] at h
  exact h.relax Subset.rfl (by rintro (j|j) v <;> exact v) le_rfl

end Front
end BGT.Gap.Power.Rotations
