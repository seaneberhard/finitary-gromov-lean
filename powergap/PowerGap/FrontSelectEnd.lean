/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSelectAdvance

/-! Initial pair and two changes of trace scale, conditional on the high-bias dichotomy. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


def Selection (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  Signal D T J P t n q 100 15560001 ∧
  Advance D T J P t n q 13200000 17600000 ∧
  Advance D T J P t n q 11500000 7050000

theorem FieldData.selection [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1506598 4506600) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 22830000)) Q P μ A C ∧
      TwoGains (relatives s B) T P t n (reachField η (tower t 22830000)) (Nat.log 2 A.card) ∧
      (HighLaw (relatives s B) T J t n (reachField η (tower t 22830000)) →
        Selection (relatives s B) T J P t n (reachField η (tower t 22830000))) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,m,l,h⟩ := z.counts g old a cp b
  obtain ⟨n,P,μ,A,C,v⟩ := m.platform z g
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  exact ⟨T,Q,law,n,P,μ,A,C,m,v,⟨v.amplify z.big g one sym rate_long l,
    v.amplify z.big g one sym rate_middle h⟩,fun k => ⟨v.signal m z k,
    v.advance m z k g rate_long l,v.advance m z k g rate_middle h⟩⟩

end Front
end BGT.Gap.Power.Rotations
