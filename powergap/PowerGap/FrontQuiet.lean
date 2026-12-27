/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairModel

/-! Extracting many separated words in the original letters that nearly fix an exceptional subspace. -/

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

open Submodule
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y : ℕ} {t : Finset I}

variable [DecidableEq (Rot E)] [Finite I]

theorem Force.quiet (h : Force s B q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (cost : 2*r ≤ finrank ℝ E) (small : finrank ℝ Pᗮ ≤ q)
    (u : Follows t B Z P D δ) (v : Follows t B Z Pᗮ T δ)
    (pos : 0 ≤ δ) (fit : 2*δ ≤ ρ) (gap : (p:ℝ)^4*(2*ρ) ≤ 1/80000)
    (slack : (p:ℝ)^4*(2*ρ) + ((p:ℝ)^8)⁻¹ ≤ σ) :
    ∃ V ⊆ (relatives t B)^(p^4), UDSeparated V (1/10000) ∧
      2^(finrank ℝ E*y) < V.card ∧ ∀ X ∈ V, Quiet P X σ := by
  classical
  let K := ((relatives t B)^(p^4)).filter (fun X => Quiet P X σ)
  have a : Approx t B (fun i => (twoParts P).act (twoInputs D T i)) Z ρ :=
    fun _ hi => (assemble_price u v pos hi).trans fit
  have flag (Y : (twoParts P).Letters) (w : Written t (twoInputs D T) (p^4) Y)
      (g : ∀ j, Flag t (twoParts P) (twoInputs D T) q j → ud (Y j) 1 ≤ ((p:ℝ)^8)⁻¹) :
      ∃ X ∈ K, ud ((twoParts P).act Y) X ≤ 1/80000 := by
    obtain ⟨X,x,e⟩ := a.word ((twoParts P).act_written w)
    rw [Nat.cast_pow] at e
    obtain ⟨A,z⟩ := two_quiet small g
    have b := (ud.tri X ((twoParts P).act Y) (pair P A 1)).trans
      (add_le_add ((ud.symm _ _).le.trans e) z)
    exact ⟨X,mem_filter.mpr ⟨x,A,b.trans slack⟩,e.trans gap⟩
  obtain ⟨S,k,e,c⟩ := uncapped (h.two sub cost u v pos fit) flag
  exact ⟨S,k.trans (filter_subset _ _),e,c,fun _ x => (mem_filter.mp (k x)).2⟩


end Front
end BGT.Gap.Power.Rotations
