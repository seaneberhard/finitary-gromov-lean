/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalizeCost

/-! The normalized four-slot contraction is incompatible with the second sign test. -/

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


open CutGram
variable [DecidableEq Ω]


variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem ThreeIndex.card (w : ThreeIndex i₀ j₀ k₀) : Fintype.card Ω = 3 := by
  have e : univ = ({i₀,j₀,k₀} : Finset Ω) := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact w.all x
  rw [← card_univ,e]
  simp [w.ab,w.ac,w.bc]

theorem Selected.no_fourth (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+37 ≤ t)
    (h : TripleFlat y (3/(finrank ℝ E:ℝ))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ j, x j = doubleRow b₀ y (j i₀) (j j₀) (j k₀))
    (support : ∀ j, x j ∈ Pᗮ)
    (mass : 1 ≤ (finrank ℝ E:ℝ)*power t 18400000 * ‖raw y‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^30 * tightTime t k η i)) : False := by
  have big := z.big
  have fp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos (by omega) 53999000).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨a,ap,j,m⟩ := normalization (mul_pos fp (power_pos (by omega) _)) mass
  rw [← w.energy eq] at j
  obtain ⟨fl,cuts⟩ := normalized_tensor z.big z.high h w eq m j
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have v := (move.scale ap.le).relax (normal_motion big z.test_room.2.1 tp m)
  refine d.forbid_cuts z cap stop d.same ((scale_energy a x).trans j)
    (fun i => Pᗮ.smul_mem _ (support i)) v ?_ fl cuts
  rw [w.card]
  exact (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) t)


end Front
end BGT.Gap.Power.Rotations
