/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietCluster
public import PowerGap.FrontGateHalt

/-! Price a separated collection through any finite chain of conditional covers. -/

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
variable [DecidableEq (Rot E)] {T : Finset (Rot E)} {c : Finset m.idx}
variable [FiniteDimensional ℝ E] [Nontrivial E] {x y : ℕ}

def pathCost (x n b : ℕ) : ℕ → ℕ
  | 0 => b
  | w+1 => b+(pathCost x n b w*x^4+x^16*n)

theorem QuietPath.count {w : ℕ} (cap : QuietPath s m f P b w J (fun _ => True))
    (params : LogParams x n k (2*η)) (dim : finrank ℝ E ≤ n)
    (ne : s.Nonempty) (gap : Narrow (relatives s (fun i => m.act (f i))) (P^4) η)
    (tiny : η ≤ invPower n 5) (sm : invPower n 5 ≤ 1/4000)
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (flags : ∀ j, J j → j ∈ c)
    (time : l*(4*2^(x^8))^w ≤ P^4)
    (inside : T ⊆ (relatives s (fun i => m.act (f i)))^l)
    (sep : UDSeparated T (invPower n 5))
    (mark : ∀ X ∈ T, Motion m.readAt c X (((2:ℝ)^k)⁻¹)) :
    T.card ≤ 2^pathCost x n b w := by
  classical
  let C := relatives s (fun i => m.act (f i))
  have sub : ∀ X ∈ C, X ∈ m.act.range := by
    intro X hx
    obtain ⟨i,_,j,_,rfl⟩ := unpack hx
    exact m.act.range.mul_mem (m.act.range.inv_mem ⟨_,rfl⟩) ⟨_,rfl⟩
  have one : 1 ∈ C := rel_one ne
  have sym : C⁻¹ = C := by
    have r : symmetric C = C := relative_symmetric ne
    simpa only [r] using symmetric_eq C
  induction w generalizing J c l T with
  | zero =>
    rw [path_start] at cap
    rw [pow_zero,mul_one] at time
    rw [idK] at mark
    rw [pathCost]
    exact cap.finish flags gap tiny (inside.trans (pow_subset_pow_right one time)) sep mark
  | succ w ih =>
    rw [path_step] at cap
    obtain ⟨J',first,next⟩ := cap
    by_cases tn : T.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp tn,card_empty]
      exact Nat.zero_le _
    rw [pow_succ',← mul_assoc] at time
    have time₀ : (l+l)*(2^(x^8)+2^(x^8)) ≤ P^4 := by
      rw [show (l+l)*(2^(x^8)+2^(x^8))=l*(4*2^(x^8)) by ring]
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans time
    have len : (l+l)*2^(x^8)*(4*2^(x^8))^w ≤ P^4 := by
      refine (Nat.mul_le_mul_right _ ?_).trans time
      rw [show l*(4*2^(x^8))=(l+l)*(2^(x^8)+2^(x^8)) by ring]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have short : l ≤ P^4 := (Nat.le_mul_of_pos_right _ (by positivity)).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans time)
    rw [idK] at mark
    obtain ⟨S,h,tight⟩ := first.cluster flags tn
      (inside.trans (pow_subset_pow_right one short)) mark
    obtain ⟨U,u,e,d⟩ := cluster_transfer m.actions sub one sym params.large params.lower
      params.upper dim params.tiny params.fine (gap.gap one sm le_rfl) time₀
      h.2.1 (h.1.trans inside) (fun _ i _ j => sep _ (h.1 i) _ (h.1 j)) tight
    have z := ih next (fun j hj => mem_filter.mpr ⟨mem_univ _,hj⟩) len
      (u.trans (filter_subset _ _)) e (fun _ vu => (mem_filter.mp (u vu)).2)
    have bound := d.trans (Nat.mul_le_mul (Nat.pow_le_pow_left z _)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (x^16) dim)))
    rw [← pow_mul,← pow_add] at bound
    rw [pathCost,pow_add]
    exact h.2.2.trans (Nat.mul_le_mul_left _ bound)

end Front
end BGT.Gap.Power.Rotations
