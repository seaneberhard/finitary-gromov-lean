/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairGrid
public import PowerGap.FrontQuietCount
public import PowerGap.FrontLayered

/-! Use the iterated cover estimate after marking the small factors. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.no_layers [Finite I] {c₀ r₀ y₀ steps : ℕ} (a : Grid t n k b P J q p v D R z w r η ε)
    (v₀ : Case G W l n h c₀) (dur : 2^(t^8) ≤ P)
    (length : P^4*2 ≤ l)
    (bound : finrank ℝ E ≤ J*r₀) (rp : 0 < r₀)
    (e : 0 ≤ δ) (apart : invPower n 5 + 2*δ ≤ 1/2000)
    (fit : 2*((P:ℝ)^4*(2*δ)+((l:ℝ)^100)⁻¹) ≤ η) (tiny : η ≤ 1/4000)
    (ne : s.Nonempty) (many : 2^(b*t^4+t^16*n) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/2000 < ud (B i) (B j))
    (mem : ∀ i ∈ s, B i ∈ G)
    (idK : (2:ℝ)^k=(P:ℝ)^8) (sm : η ≤ invPower n 5)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (time : 2^(t^8)*(4*2^(t^8))^steps ≤ P)
    (cost : pathCost t n (n*y₀) steps ≤ n*y)
    (obj : Layered steps s B q r₀ y₀ P δ) : False := by
  classical
  obtain ⟨M,Z,f₁,num,close,cap⟩ := obj
  let d := univ.filter (fun i : M.idx => finrank ℝ (M.block i).pts ≤ q)
  let f := univ.filter (fun j : M.idx => FixedOn s (fun i => f₁ i j))
  have sub : ∀ i ∈ s, M.act (f₁ i) ∈ M.act.range := fun i _ => ⟨f₁ i,rfl⟩
  have ap : Approx s B (fun i => M.act (f₁ i)) Z δ := close
  have cg := v₀.shadow (ap.admits mem) (by positivity) length
    (by rw [Nat.cast_pow]; exact fit) tiny
  have size : d.card ≤ J := by
    have all := Nat.le_of_mul_le_mul_right (num.trans bound) rp
    exact (card_le_univ d).trans all
  refine a.forbid_twice (d:=d) (f:=f) v₀.dim dur ne many (ap.apart sep apart) sub cg
    ?_ room₀ (fun _ x => (mem_filter.mp x).2) size ?_
  · have flags : ∀ j, Flag s M f₁ q j → j ∈ d ∪ f := by
      intro j h
      exact mem_union.mpr (h.imp (fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
        fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
    have lim : (2^(t^8)*P^3)*(4*2^(t^8))^steps ≤ P^4 := by
      convert Nat.mul_le_mul_right (P^3) time using 1 <;> ring
    have v := cap.relax Subset.rfl (fun _ h => h) (Nat.mul_le_mul_right y₀ v₀.dim)
    intro K inc dist motion
    exact (v.count a.params v₀.dim ne cg sm (a.bounds size).1 idK flags lim inc dist motion).trans
      (Nat.pow_le_pow_right (by decide) cost)
  intro j hj
  simp only [M.read_act]
  exact (mem_filter.mp hj).2

end Front
end BGT.Gap.Power.Rotations
