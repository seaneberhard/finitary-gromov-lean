/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandConcentration
public import PowerGap.PlaneInduction

/-! Use induction on the common invariant summands and return a large separated cluster to the original dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]
  {t ℓ : ℕ} {A₀ L : Finset (Rot E)}

set_option exponentiation.threshold 4000000

variable [DecidableEq (Rot P)] [Nontrivial P] {Q₀ T₀ e i : ℕ}

set_option maxHeartbeats 600000 in
theorem PlaneBounds.no_cluster
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ
      (invPower (t^300001) 5) (wordEps (t^117300)))
    (f : Spectrum.Selection (angleValues N) g (t^(e-117250)) c)
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (lift : ∀ X ∈ (addInverses B₀)^(2^(t^117300)),
      ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (big : 2^k ≤ t) (size : 2^64 ≤ k) (large : 600003 ≤ Q₀)
    (low : Q₀ ≤ T₀) (high : T₀ ≤ t) (e₀ : 279000 ≤ e) (i₀ : i ≤ 37000)
    (le : t^e*Q₀^300001 ≤ T₀^300001) (dim : finrank ℝ E ≤ t^300001)
    (precision : wordEps (t^117300) ≤ wordEps (101*t^117100))
    (price : (l+3)*2 ≤ t^(e+117400-i))
    (sep : UDSeparated B₀ (invPower (t^300001) 5))
    (ind : ShorterPacking Q₀ T₀)
    (blocks : c.card ≤ t^(117500-i))
    (fit : 2*σ+1/1000 ≤ 1/2) (ok : wordEps (t^117300) ≤ invPower (t^300001) 5)
    (test : 4*(dR E*invPower t (ℓ+3)) ≤ (c.card:ℝ)*(t^(e-117250):ℕ))
    (cheap : 20*finrank ℝ E+(l+3)*2 ≤ t^300004)
    (room : ℓ+8 < 36310) (rank : t^191996 ≤ finrank ℝ E)
    (one : 1 ∈ L) (mem : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ L)
    (ctr : ∀ U ∈ L, Commute J (op U)) (bad : ¬ HigherStart t ℓ J L) :
    B₀.card < 2^(t^(e+117400-i)) := by
  by_contra! many
  obtain ⟨A,a,y,v,z,n⟩ := p.induct (actions_inside (axesIn N c)) sub lift big size large low
    high e₀ i₀ le dim precision price sep many (c := univ)
    (fun j _ => action_metric j) ind
    (fun j _ => (axesIn_rank N j).le.trans (f.dims _ j.property).2) (by
      rw [card_univ,Fintype.card_coe]
      exact blocks)
  have nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) n)
  obtain ⟨B,b,eq,ne,mass,u⟩ := p.return_cluster f fit ok nonempty a y v z
  have hi : invPower t (ℓ+3) ≤ meanScore B := by
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (test.trans mass)
      (by norm_num : (0:ℝ) < 4)) dR_pos
  have q := p.concentration room (by omega) rank one mem ctr bad b ne hi u
  rw [eq] at q
  exact n.not_ge (q.trans (Nat.pow_le_pow_right (by decide) cheap))

end Sketch
end BGT.Gap.Power.Rotations
