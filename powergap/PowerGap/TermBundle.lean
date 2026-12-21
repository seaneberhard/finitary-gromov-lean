/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermFront
public import PowerGap.TermPass
public import PowerGap.TermPriceAll
public import PowerGap.TermRange
public import PowerGap.TermFinish
public import PowerGap.RotationNets

/-! A bound for one conjugacy cell under explicit spectral and payment conditions. -/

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
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u t w : ℕ}
set_option exponentiation.threshold 120000000

set_option maxHeartbeats 1400000 in
theorem terminal_bundle [Nontrivial E] [Nontrivial P]
    (one : 1 ∈ T) (sym : T⁻¹ = T) (seed : W ∈ T)
    (p : TerminalScalar ((T^8)^(lastHorizon u)) J P (termE u 904180) (invPower u 72000000))
    (invariant : ∀ X ∈ T, commError P.starProjection X ≤ termE u 904180)
    (z : Shadows P.subtypeₗᵢ W L (4*termE u 904180))
    (f : Spectrum.Selection (angleValues L) (invPower u 6000000) m c)
    (first : TermPayment u w (2*m) c.card)
    (second : TermPayment u w (univ \ c.biUnion id).card 1)
    (big : 6000001 ≤ t) (lo : t^13900000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001) (rich : u*u^3000001 ≤ w)
    (grow : finrank ℝ E*u^901000 ≤ w) (width : (finrank ℝ Pᗮ)^2 ≤ w)
    (sub : C ⊆ T) (h : Apart C (fixedR u))
    (y : ∀ V ∈ C, separation (turn W U) (turn W V) ≤ fixedS u) :
    C.card ≤ 2^(u^43*w) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl|ne
  · simp
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  let A : C → Rot E := fun X => X.val
  obtain ⟨_,_,tiny,_⟩ := termE_small b
  choose G left right corr using fun X : C =>
    terminal_correct (termE_pos _ _).le tiny (invariant X (sub X.property))
  have a : 1 ∈ T^8 := one_mem_pow one
  have i : (T^8)⁻¹ = T^8 := by rw [← inv_pow,sym]
  obtain ⟨inside,outer,inner,pair⟩ := terminal_range a i big lo
  have v (X Y : C) := terminal_pair one sym (sub X.property) (sub Y.property) seed
  have sep (X : C) (_ : X ∈ univ) (Y : C) (_ : Y ∈ univ) (e : X ≠ Y) :
      fixedR u < ud (A X) (A Y) :=
    (h _ X.property _ Y.property (fun t => e (Subtype.ext t))).trans_le (separation_le _ _)
  have tight (X : C) (_ : X ∈ univ) (Y : C) (_ : Y ∈ univ) :
      ud (turn W (A X)) (turn W (A Y)) ≤ invPower u 72000000 := by
    have q : separation (turn W (A X)) (turn W (A Y)) ≤ 2*fixedS u := by
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (point (turn W U)) _).trans
        (add_le_add ((separation_symm _ _).le.trans (y _ X.property)) (y _ Y.property))
    exact (op_le_separation _ _).trans
      ((mul_le_mul_of_nonneg_left q (sqrt_nonneg _)).trans
        (terminal_conjugates b (dR_nonneg E) (Nat.cast_le.mpr dim)))
  have en : (univ : Finset C).Nonempty := by
    obtain ⟨X,x⟩ := ne
    exact ⟨⟨X,x⟩,mem_univ _⟩
  obtain ⟨s,r,j,g⟩ := terminal_front (f:=A) (g':=G) p b z
    (fun x _ y _ => (v x y).1) inside (fun x _ y _ => inside (v x y).2)
    (fun x _ => left x) (fun x _ => right x) (fun x _ => corr x) en sep tight
  obtain ⟨B,um,s₀,r₀⟩ := terminal_pass p g outer big lo hi dim r.2.1 j
  have price := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < u)
    (by decide : 888501 ≤ 901000))).trans grow
  have o : 1 ∈ (T^8)^(firstTurn t) := one_mem_pow a
  have k : ((T^8)^(firstTurn t))⁻¹ = (T^8)^(firstTurn t) := by rw [← inv_pow,i]
  have stop := terminal_finish p o k (Finset.Subset.refl _) inner pair r₀
    (mul_nonneg (Nat.cast_nonneg _) (termE_pos _ _).le) (first_errors big lo).2.2
    um f price first second big lo hi dim rich
  have done := terminal_cost big lo grow width r.2.2 s₀ stop
  rwa [card_univ,Fintype.card_coe] at done

end Sketch
end BGT.Gap.Power.Rotations
