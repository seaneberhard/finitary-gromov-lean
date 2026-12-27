/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProbeTime

/-! Pay only for the untagged probes on good coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


theorem Turning.probe_cell (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (u₀ : Ω → Table M₀ D₀)
    (w : Z ∈ D^q) {r : Finset ↥R} (ne : r.Nonempty) :
    ∃ s, Shrink r s (2^(((t^20)^9+3)*(Fintype.card (Ω × M₀)*finrank ℝ E))) ∧
      ∀ a ∈ s, ∀ c ∈ s, ∀ i j,
        ‖((a.val*Z)⁻¹*(c.val*Z)) (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower (t^20) 9)⁻¹ := by
  let T := Ω × M₀
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b₀ z₀ (u₀ p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨s,sub,_,keep,rec⟩ := fix_tuple ne Subtype.val (fun x => Z (v (e.symm x)))
    (fun x => (Z.norm_map _).le.trans (vn _)) ((t^20)^9) (-1)
  refine ⟨s,labels_keep ne sub keep,fun a ha c hc i j => ?_⟩
  have m (p : T) : ‖((a.val*Z)⁻¹*(c.val*Z)) (v p)-v p‖ ≤ (tower (t^20) 9)⁻¹ := by
    have d := rec c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (a.val*Z).norm_map,map_sub]
    change ‖(a.val*Z) ((a.val*Z).symm ((c.val*Z) (v p)))-(a.val*Z) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b₀ _ tag (inv_nonneg.mpr (tower_pos _ _).le)
    j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := h.rotated rk fix w a.property c.property _ (bad _ (mem_compl.mp hx))
  rw [b₀.orthonormal.norm_eq_one,mul_one] at l
  exact l.trans ((probe_margin big).1.trans (probe_margin big).2)

end Front
end BGT.Gap.Power.Rotations
