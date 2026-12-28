/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapFirst
public import PowerGap.FrontLayerRoot

/-! No model with a chain of low conditional prices survives the two local estimates. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E]
    {u : Model E} {d f : Finset u.idx}

variable {Base β γ : ℕ}

theorem Grid.no_series [Finite I] {steps : ℕ} {F₀ : I → u.Letters}
    (table : Grid t n k b P J q p v D R z w r η ε)
    (hi : n ≤ 2^t) (time : ∃ r' : ℕ, w^r' ≤ P ∧ (n^60)^3 < (v/2)^r'*Base)
    (rich : 4*cardRate t^z*β ≤ Base)
    (room₀ : (q*(2*v^R)*J+(linkBits t (n*y) β steps*t^4+β))*cardRate t^z < Base)
    (dim : finrank ℝ E ≤ n) (dur : firstLength t ≤ P)
    (ne : s.Nonempty) (many : 2^(Base*t^4+β) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 300 < ud (u.act (F₀ i)) (u.act (F₀ j)))
    (moves : MovesWithin (relatives s (fun i => u.act (F₀ i))) u.readAt (P^4) t k (invPower n 300) β)
    (pay : FineCells ((relatives s (fun i => u.act (F₀ i)))^(P^4)) ε (invPower n 300) (2^Base))
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (fine : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ invPower n 300)
    (span : firstLength t*P^3*(2*2^(t^8))^steps ≤ P^4)
    (count : Fintype.card u.idx ≤ J)
    (cap : QuietPath s u F₀ P (n*y) steps (Flag s u F₀ q) (fun _ => True)) : False := by
  classical
  let d := univ.filter (fun i : u.idx => finrank ℝ (u.block i).pts ≤ q)
  let f := univ.filter (fun j : u.idx => FixedOn s (fun i => F₀ i j))
  let C := relatives s (fun i => u.act (F₀ i))
  have sub : ∀ i ∈ s, u.act (F₀ i) ∈ u.act.range := fun i _ => ⟨_,rfl⟩
  have src : ∀ X ∈ C, X ∈ u.act.range := by
    intro X x
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack x
    exact u.act.range.mul_mem (u.act.range.inv_mem (sub _ hi)) (sub _ hj)
  have one : 1 ∈ C := rel_one ne
  have sym : C⁻¹ = C := relatives_inv s (fun i => u.act (F₀ i))
  have shift : MoveAt C u.readAt (P^4) t k (invPower n 300) β := moves.self one sym
  have size : d.card ≤ J := (card_le_univ d).trans count
  have stable : ∀ j ∈ f, FixedOn s (fun i => u.readAt j (u.act (F₀ i))) := by
    intro j hj
    simp only [u.read_act]
    exact (mem_filter.mp hj).2
  obtain ⟨T,h,e,r⟩ := first_fixed ne many sep sub stable shift table.pwr
    (by have := table.params.large; omega)
  have flags : ∀ j, Flag s u F₀ q j → j ∈ f ∪ d := by
    intro j h
    exact mem_union.mpr (h.symm.imp (fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
      fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
  have sh : T ⊆ C^(firstLength t) := h.trans (filter_subset _ _)
  have subT : ∀ X ∈ T, X ∈ u.act.range := fun _ x => closed_word src (sh x)
  have motion := sym_small (b:=f) u.actions subT (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹)
    (fun _ x => (mem_filter.mp (h x)).2)
  have bp : firstLength t*P ≤ P^4 := by
    refine (Nat.mul_le_mul_right P dur).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right table.pwr (by decide)
  have d₀ := sym_subset one sym sh
  have paid : FineCells ((symmetric T)^P) ε (invPower n 300) (2^Base) :=
    fun S v => pay S (fun _ x => pow_subset_pow_right one bp (word_charge d₀ (v x)))
  have first : 1 ∈ symmetric T := mem_insert_self _ _
  have inv := symmetric_inverse T
  refine table.paid hi time rich room₀ dim (sym_in subT) first inv (moves bp d₀ first inv)
    paid (fun _ x => mem_insert_of_mem (mem_union_left _ x)) e r ?_ motion
    (fun _ x => (mem_filter.mp x).2) size
  intro U z dist tiny
  exact cap.with_price ne shift fine idK flags span (fun _ x => word_charge d₀ (z x)) dist tiny

end Front
end BGT.Gap.Power.Rotations
