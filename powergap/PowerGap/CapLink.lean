/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldDirect
public import PowerGap.FrontQuietCount

/-! The last conditional cover, using displacement on every coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}
open scoped Classical
variable {J : m.idx → Prop}
variable [DecidableEq (Rot E)] {T : Finset (Rot E)} {c : Finset m.idx}
variable {x y β : ℕ} {ν : ℝ}

theorem Model.last_point {D : Finset (Rot E)} {σ : ℝ}
    (sub : ∀ X ∈ D, X ∈ m.act.range) (sep : UDSeparated D ν)
    (all : ∀ X ∈ D, Motion m.readAt univ X σ)
    (pos : 0 ≤ σ) (tight : σ+σ ≤ ν) : D.card ≤ 1 := by
  have near : ∀ X ∈ D, ud X 1 ≤ σ := by
    intro X h
    refine (m.detect (sub _ h) m.act.range.one_mem pos).mpr ?_
    intro j
    rw [m.actions.unit]
    exact all X h j (mem_univ _)
  exact card_le_one.mpr (by
    intro U u V v
    by_contra e
    exact (sep U u V v e).not_ge (((ud.tri _ 1 _).trans
      (add_le_add (near U u) ((ud.symm _ _).le.trans (near V v)))).trans tight))

theorem QuietLink.stop (cap : QuietLink s m f P b J (fun _ => True))
    (flags : ∀ j, J j → j ∈ c)
    (shift : MoveAt (relatives s (fun i => m.act (f i))) m.readAt (P^4) x k ν β)
    (fine : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ ν) (ne : T.Nonempty)
    (inside : T ⊆ (relatives s (fun i => m.act (f i)))^(P^4))
    (sep : UDSeparated T ν)
    (mark : ∀ X ∈ T, Motion m.readAt c X (((P:ℝ)^8)⁻¹)) :
    T.card ≤ 2^(b+β) := by
  obtain ⟨S,⟨a,ne',pay⟩,tight⟩ := cap.cluster flags ne inside mark
  obtain ⟨D,d,dist,count⟩ := shift le_rfl ne' (a.trans inside)
    (fun U u V v => sep U (a u) V (a v)) tight
  have sub : ∀ X ∈ relatives s (fun i => m.act (f i)), X ∈ m.act.range := by
    intro X hx
    obtain ⟨i,_,j,_,rfl⟩ := unpack hx
    exact m.act.range.mul_mem (m.act.range.inv_mem ⟨_,rfl⟩) ⟨_,rfl⟩
  have yes (p : m.idx → Prop) (ok : ∀ j, p j) (j) : j ∈ univ.filter p :=
    mem_filter.mpr ⟨mem_univ _,ok _⟩
  have z := Model.last_point (m:=m) (σ:=((2:ℝ)^k)⁻¹) (D:=D) (fun _ h => closed_word sub (mem_filter.mp (d h)).1)
    dist (fun _ h j _ => (mem_filter.mp (d h)).2 j (yes _ (fun _ => trivial) j)) (by positivity) fine
  have last := count.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z (x^4)))
  rw [one_pow,one_mul] at last
  rw [pow_add]
  exact pay.trans (Nat.mul_le_mul_left _ last)

end Front
end BGT.Gap.Power.Rotations
