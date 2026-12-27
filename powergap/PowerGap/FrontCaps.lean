/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWords

/-! How much can the model do by words that barely move all the small or frozen coordinates? -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}

def Flag (s : Finset I) (m : Model E) (f : I → m.Letters) (q : ℕ) (j : m.idx) : Prop :=
  finrank ℝ (m.block j).pts ≤ q ∨ FixedOn s (fun i => f i j)

def Capped (s : Finset I) (m : Model E) (f : I → m.Letters) (q P b : ℕ) : Prop :=
  ∀ {K : Type} [Finite K] (u : Finset K) (Y : K → m.Letters),
    (∀ i ∈ u, Written s f (P^4) (Y i)) →
    (∀ j, Flag s m f q j → ∀ i ∈ u, ud (Y i j) 1 ≤ ((P:ℝ)^8)⁻¹) →
    price u (fun i => m.act (Y i)) (1/4000) ≤ 2^b

theorem Flag.sub {j : m.idx} (u : Flag s m f q j) (a : t ⊆ s) : Flag t m f q j :=
  u.imp_right fun v i hi k hk => v i (a hi) k (a hk)

theorem Capped.sub (v : Capped s m f q P b) (a : t ⊆ s) : Capped t m f q P b := by
  intro K _ u Y y w
  exact v u Y (fun i hi => (y i hi).sub a) (fun j h => w j (h.sub a))

theorem Capped.mono (v : Capped s m f q P b) (a : b ≤ b') : Capped s m f q P b' := by
  intro K _ u Y y w
  exact (v u Y y w).trans (Nat.pow_le_pow_right (by decide) a)

theorem Capped.all (pos : 80000 ≤ P) (all : ∀ j, Flag s m f q j) :
    Capped s m f q P b := by
  intro K _ u Y _ close
  apply cells.bound
  refine ⟨fun _ => 0,?_,?_⟩
  · exact (card_le_one.mpr (by
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := mem_image.mp ha
      obtain ⟨_,_,rfl⟩ := mem_image.mp hb
      rfl)).trans (Nat.one_le_iff_ne_zero.mpr (by positivity))
  intro i hi j hj _ _
  apply (m.metric _ _ _ (by norm_num)).mpr
  intro l
  refine (ud.tri _ 1 _).trans ?_
  rw [ud.symm 1]
  have bound := inv_small (by exact_mod_cast pos : 80000 ≤ (P:ℝ)) (by decide : 1 ≤ (8:ℕ))
  exact (add_le_add (close l (all l) i hi) (close l (all l) j hj)).trans
    (by linarith only [bound])

end Front
end BGT.Gap.Power.Rotations
