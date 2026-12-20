/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianRigid

/-! In a rigid family it suffices to pay for a vector net, including dimensions zero and one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {I : Type} {s : Finset I} {Y : I → Rot E} {σ : ℝ}

variable [Finite I]

theorem rigid_price (hard : Rigid s (fun i => op (Y i)) 1 τ)
    (c : NearComm s Y ε) (pg : 0 < g)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*(8*ε)) ≤ τ)
    (p : 0 < a) (size : 1+a ≤ 2^l*a) (room : (4*a)^2+2*((finrank ℝ E:ℝ)*g) ≤ ρ^2)
    (q : 4*a ≤ ρ) : cost s (fun i => op (Y i)) ρ ≤ 2^(l*finrank ℝ E) := by
  by_cases d : 2 ≤ finrank ℝ E
  · let b := stdOrthonormalBasis ℝ E
    let v : E := b ⟨0,by omega⟩
    have hv : ‖v‖ = 1 := b.orthonormal.norm_eq_one _
    refine le_trans ?_ (volume_cost s (fun i => Y i v) p (by ring_nf; exact le_rfl :
      (a+a)+(a+a) ≤ 4*a) size (fun i _ => by rw [LinearIsometryEquiv.norm_map,hv]))
    obtain ⟨f,k,h⟩ := realization s (fun i => Y i v) (4*a)
    refine cells.bound ⟨f,k,fun i hi j hj ne e => ?_⟩
    obtain ⟨θ,u⟩ := rigid_distance hard d c pg fit hi hj
    apply scalar_gram_diameter u hv (by linarith only [p,q])
    exact le_trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (h i hi j hj ne e) 2) _) room
  have h := volume_cost s (fun i => op (Y i)) p (by linarith only [q] :
    (a+a)+(a+a) ≤ ρ) size (fun i _ => norm_op _)
  have e : finrank ℝ E * finrank ℝ E = finrank ℝ E := by
    interval_cases h : finrank ℝ E <;> decide
  rwa [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).finrank_eq,
    Module.finrank_linearMap,e] at h

end Sketch
end BGT.Gap.Power.Rotations
