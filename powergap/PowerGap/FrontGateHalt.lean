/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGate
public import PowerGap.FrontConstraint
public import PowerGap.FrontMarked
public import PowerGap.FrontJointDamp

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Pay once for the selected coordinates and keep one cell. -/

section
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

theorem Gate.cluster (cap : Gate s m f J q P b)
    (flags : ∀ j, Flag s m f q j → j ∈ c)
    (ne : T.Nonempty) (inside : T ⊆ (relatives s (fun i => m.act (f i)))^(P^4))
    (mark : ∀ X ∈ T, Motion m.readAt c X (((P:ℝ)^8)⁻¹)) :
    ∃ S, Shrink T S (2^b) ∧ Cluster m.readAt (univ.filter J) S (1/2000+1/2000) := by
  choose Y w g using fun i : ↥T => m.represent f (inside i.prop)
  have u := cap.1 T.attach Y (fun i _ => w i) (by
    intro j hj i _
    have h := mark _ i.prop j (flags j hj)
    rw [← g i,m.read_act] at h
    exact h)
  obtain ⟨v,a,z⟩ := shrink_cost (R:=fun i => m.act (m.mask J (Y i)))
    (attach_nonempty_iff.mpr ne) (by norm_num) u
  refine ⟨v.image Subtype.val,⟨?_,a.2.1.image _,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.prop
  · rw [card_image_of_injective _ Subtype.val_injective,← card_attach (s:=T)]
    exact a.2.2
  intro j hj X hx Z hz
  obtain ⟨i,u,rfl⟩ := mem_image.mp hx
  obtain ⟨l,w,rfl⟩ := mem_image.mp hz
  rw [← g i,← g l,m.read_act,m.read_act]
  exact (Model.in_mask (mem_filter.mp hj).2 (by norm_num : (0:ℝ) ≤ 1/4000)
    (z i u l w)).trans (by norm_num)

end

/-! The last test bounds separated words on the whole model. -/

section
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

theorem Gate.finish (cap : Gate s m f J q P b)
    (gap : Narrow (relatives s (fun i => m.act (f i))) (P^4) η)
    (tiny : η ≤ δ)
    (inside : T ⊆ (relatives s (fun i => m.act (f i)))^(P^4))
    (sep : UDSeparated T δ)
    (mark : ∀ X ∈ T, Motion m.readAt (univ.filter J) X (((P:ℝ)^8)⁻¹)) :
    T.card ≤ 2^b := by
  choose Y w g using fun i : ↥T => m.represent f (inside i.prop)
  have u := cap.2 T.attach Y (fun i _ => w i) (by
    intro j hj i _
    have h := mark _ i.prop j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    rw [← g i,m.read_act] at h
    exact h)
  rw [← card_attach (s:=T)]
  refine le_trans ?_ u
  apply card_le_cost
  intro i _ j _ diff
  change 1/4000 < ud (m.act (Y i)) (m.act (Y j))
  rw [g i,g j]
  by_contra! close
  exact (sep _ i.prop _ j.prop (fun v => diff (Subtype.ext v))).not_ge
    ((gap _ (inside i.prop) _ (inside j.prop) close).trans tiny)

end

/-! One further application of the local transfer takes the first price bound to the second. -/

section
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

theorem Gate.halt (cap : Gate s m f J q P b)
    (params : LogParams x n k (2*η)) (dim : finrank ℝ E ≤ n)
    (ne : s.Nonempty) (gap : Narrow (relatives s (fun i => m.act (f i))) (P^4) η)
    (tiny : η ≤ invPower n 5) (sm : invPower n 5 ≤ 1/4000)
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (flags : ∀ j, Flag s m f q j → j ∈ c)
    (time : (l+l)*(2^(x^8)+2^(x^8)) ≤ P^4)
    (cost : b+(b*x^4+x^16*n) ≤ n*y) :
    Halt m c (relatives s (fun i => m.act (f i))^l) k n y := by
  classical
  intro T inside sep mark
  by_cases tn : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp tn,card_empty]
    exact Nat.zero_le _
  let C := relatives s (fun i => m.act (f i))
  have sub : ∀ X ∈ C, X ∈ m.act.range := by
    intro X hx
    obtain ⟨i,_,j,_,rfl⟩ := unpack hx
    exact m.act.range.mul_mem (m.act.range.inv_mem ⟨_,rfl⟩) ⟨_,rfl⟩
  have one : 1 ∈ C := rel_one ne
  have sym : C⁻¹ = C := by
    have r : symmetric C = C := relative_symmetric ne
    simpa only [r] using symmetric_eq C
  have len : (l+l)*2^(x^8) ≤ P^4 := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans time
  have short : l ≤ P^4 := (Nat.le_add_right _ _).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans len)
  rw [idK] at mark
  obtain ⟨S,h,tight⟩ := cap.cluster flags tn
    (inside.trans (pow_subset_pow_right one short)) mark
  obtain ⟨U,u,e,d⟩ := cluster_transfer m.actions sub one sym params.large params.lower
    params.upper dim params.tiny params.fine (gap.gap one sm le_rfl) time
    h.2.1 (h.1.trans inside) (fun _ i _ j => sep _ (h.1 i) _ (h.1 j)) tight
  rw [idK] at u
  have z := cap.finish gap tiny ((u.trans (filter_subset _ _)).trans
    (pow_subset_pow_right one len)) e (fun _ vu => (mem_filter.mp (u vu)).2)
  have bound := d.trans (Nat.mul_le_mul (Nat.pow_le_pow_left z _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (x^16) dim)))
  rw [← pow_mul,← pow_add] at bound
  exact h.2.2.trans ((Nat.mul_le_mul_left _ bound).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) cost)))

end

end Front
end BGT.Gap.Power.Rotations
