/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapSeries
public import PowerGap.FrontDirect

/-! Lifting the local estimates through the common translation of a product model. -/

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

omit [FiniteDimensional ℝ E] in
def Carries (G : Finset (Rot E)) (P t k n Base β : ℕ) (ε δ : ℝ) : Prop :=
  ∀ {u : Model E} {C : Finset (Rot E)}, 1 ∈ C → (∀ X ∈ C, X ∈ u.act.range) →
    Admits LinearIsometry.id C G 2 (2*δ) →
    MovesWithin C u.readAt (P^4) t k (invPower n 300) β ∧
    FineCells (C^(P^4)) ε (invPower n 300) (2^Base)

theorem Grid.no_model [Finite I] {steps r₀ : ℕ} (table : Grid t n k b P J q p v D R z w r η ε)
    (hi : n ≤ 2^t) (time : ∃ r' : ℕ, w^r' ≤ P ∧ (n^60)^3 < (v/2)^r'*Base)
    (rich : 4*cardRate t^z*β ≤ Base)
    (room₀ : (q*(2*v^R)*J+(linkBits t (n*y) β steps*t^4+β))*cardRate t^z < Base)
    (dim : finrank ℝ E ≤ n) (dur : firstLength t ≤ P)
    (source : Carries G P t k n Base β ε δ)
    (apart : invPower n 300 + 2*δ ≤ 1/2000)
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (fine : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ invPower n 300)
    (span : firstLength t*P^3*(2*2^(t^8))^steps ≤ P^4)
    (bound : finrank ℝ E ≤ J*r₀) (rp : 0 < r₀)
    (ne : s.Nonempty) (many : 2^(Base*t^4+β) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/2000 < ud (B i) (B j))
    (mem : ∀ i ∈ s, B i ∈ G)
    (obj : Layered steps s B q r₀ y P δ) : False := by
  classical
  obtain ⟨M,Z,f₁,num,close,cap⟩ := obj
  have ap : Approx s B (fun i => M.act (f₁ i)) Z δ := close
  have sub : ∀ X ∈ relatives s (fun i => M.act (f₁ i)), X ∈ M.act.range := by
    intro X x
    obtain ⟨i,_,j,_,rfl⟩ := unpack x
    exact M.act.range.mul_mem (M.act.range.inv_mem ⟨_,rfl⟩) ⟨_,rfl⟩
  obtain ⟨moves,pay⟩ := source (u:=M) (rel_one ne) sub (ap.admits mem)
  have price := cap.relax Subset.rfl (fun _ h => h) (Nat.mul_le_mul_right y dim)
  exact table.no_series hi time rich room₀ dim dur ne many (ap.apart sep apart) moves pay
    idK fine span (Nat.le_of_mul_le_mul_right (num.trans bound) rp) price

end Front
end BGT.Gap.Power.Rotations
