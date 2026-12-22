/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerSummands
public import PowerGap.SummandBudget

/-! Charge the inductive bound on each cell and the phase labels only once per conjugator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {t e i l d q k Q₀ T₀ : ℕ} {ξ χ ω σ w : ℝ}

set_option exponentiation.threshold 25000000

variable {L : Finset (Rot E)}

set_option maxHeartbeats 900000 in
theorem PlaneBounds.total
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^3000001) 5) (wordEps (t^851900)))
    (pay : SummandBudget t e i K₁ h₁ J₁ p₁ (finrank ℝ E) r l q ε σ ω ξ χ g w)
    (big : 2^k ≤ t) (size : 2^64 ≤ k)
    (fund : LocalPayment t (e-h₁) (h₁+4-i) (e+J₁-i))
    (one : 1 ∈ T) (sym : T⁻¹ = T) (incl : T ⊆ D) (inside : T^(2^(t^851900)) ⊆ D)
    (has : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t (i-3) J L)
    (y : W ∈ D) (light : PairAllowance (t^K₁) W p₁)
    (a : Apart a₀ 1) (sub : ∀ U ∈ a₀, ∀ Y ∈ a₀, U⁻¹*Y ∈ T)
    (msh : Mesh J (a₀.image (turn W)) b₀)
    (turns : ∀ U ∈ a₀, ∀ V ∈ a₀, (turn W U)⁻¹*turn W V ∈ C) :
    a₀.card ≤ 2^(t^(e+J₁-i))*(2^((l+3)*2)*b₀.card) := by
  classical
  have dp : 0 < finrank ℝ E := finrank_pos
  have h := pay.many
  have z := p.plane.codim
  have x := P.finrank_add_finrank_orthogonal
  let : Nontrivial P := finrank_pos_iff.mp (by omega : 0 < finrank ℝ P)
  obtain ⟨N,v,c,eq,f⟩ := p.weightedSelection y light pay.small pay.trace pay.trim pay.cost pay.cover
    pay.pos pay.span (pow_pos (lt_of_lt_of_le (by positivity) big) _) pay.many
  have scale : dR P^2*(g⁻¹*(9*ε)) ≤ ξ := by
    have a : dR P ≤ dR E := Nat.cast_le.mpr P.finrank_le
    have h₀ := p.pos
    have n := pay.pos
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dR_nonneg _) a 2)
      (by positivity)).trans pay.fit
  refine p.arc.cells msh turns ?_
  intro U u B same
  obtain ⟨A,card,b,m,sep⟩ := p.alphabet f pay.pos pay.small scale
    (by rw [eq]; exact pay.pinch) (by rw [eq]; exact pay.price)
    pay.nn pay.single pay.length one sym incl inside y v a (sub U u) same
  rw [← card]
  exact (p.no_cluster f b m big size fund pay.hi
    pay.precision pay.labels sep (eq.le.trans pay.blocks) pay.codim pay.tiny pay.relax pay.slack
    (by rw [eq]; exact pay.test) pay.cheap pay.room pay.rank has mem ctr bad).le

end Sketch
end BGT.Gap.Power.Rotations
