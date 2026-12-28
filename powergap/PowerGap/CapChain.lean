/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapLink

/-! Counting a chain of conditional covers at the cost of the local estimate. -/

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

def linkBits (x b β : ℕ) : ℕ → ℕ
  | 0 => b+β
  | w+1 => b+(linkBits x b β w*x^4+β)

theorem QuietPath.with_price {w : ℕ} (cap : QuietPath s m f P b w J (fun _ => True))
    (ne : s.Nonempty)
    (shift : MoveAt (relatives s (fun i => m.act (f i))) m.readAt (P^4) x k ν β)
    (fine : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ ν)
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (flags : ∀ j, J j → j ∈ c)
    (time : l*(2*2^(x^8))^w ≤ P^4)
    (inside : T ⊆ (relatives s (fun i => m.act (f i)))^l)
    (sep : UDSeparated T ν)
    (mark : ∀ X ∈ T, Motion m.readAt c X (((2:ℝ)^k)⁻¹)) :
    T.card ≤ 2^linkBits x b β w := by
  classical
  let C := relatives s (fun i => m.act (f i))
  have one : 1 ∈ C := rel_one ne
  induction w generalizing J c l T with
  | zero =>
    rw [path_start] at cap
    rw [pow_zero,mul_one] at time
    rw [idK] at mark
    rw [linkBits]
    by_cases tn : T.Nonempty
    · exact cap.stop flags shift fine tn (inside.trans (pow_subset_pow_right one time)) sep mark
    rw [not_nonempty_iff_eq_empty.mp tn,card_empty]
    exact Nat.zero_le _
  | succ w ih =>
    rw [path_step] at cap
    obtain ⟨J',first,next⟩ := cap
    by_cases tn : T.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp tn,card_empty]
      exact Nat.zero_le _
    have short : l ≤ P^4 := (Nat.le_mul_of_pos_right _ (by positivity)).trans time
    rw [pow_succ',← mul_assoc,← mul_assoc l,mul_two] at time
    rw [idK] at mark
    obtain ⟨S,h,tight⟩ := first.cluster flags tn
      (inside.trans (pow_subset_pow_right one short)) mark
    obtain ⟨U,u,e,d⟩ := shift short h.2.1 (h.1.trans inside)
      (fun _ i _ j => sep _ (h.1 i) _ (h.1 j)) tight
    have z := ih next (fun j hj => mem_filter.mpr ⟨mem_univ _,hj⟩) time
      (u.trans (filter_subset _ _)) e (fun _ vu => (mem_filter.mp (u vu)).2)
    have bound := d.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z (x^4)))
    rw [← pow_mul,← pow_add] at bound
    rw [linkBits,pow_add]
    exact h.2.2.trans (Nat.mul_le_mul_left _ bound)

end Front
end BGT.Gap.Power.Rotations
