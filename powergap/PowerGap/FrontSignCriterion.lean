/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignRaw

/-! A necessary variance cost for every admissible tensor, charging one vector per probe. -/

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

theorem FieldData.sign_criterion (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^81122800))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^13350000)
    (np : 0 < n) (sz : n ≤ t^27187000) (fee : Fintype.card Ω*n ≤ t^27187000)
    (pad : 4*Fintype.card Ω ≤ n)
    (rk : finrank ℝ P ≤ t^53935000)
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^53935000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (power t 517)⁻¹ < (finrank ℝ E:ℝ)*signLoss n z₀ (Pᗮ.starProjection ∘ x) := by
  by_contra! h
  have g := z.big
  have tp : 6000001 ≤ t := by omega
  have dp : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  have : NeZero n := ⟨np.ne'⟩
  obtain ⟨f,tag⟩ := some_tag z₀
  have m := variance_budget z.big dp h
  have r := inv_pos.mpr (mul_pos dp (power_pos tp 516))
  obtain ⟨u₀,a,e⟩ := sign_list (M₀:=Fin n) (y:=Pᗮ.starProjection ∘ x) tag en r
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  obtain ⟨O,sym,sm,eq⟩ := sample_error P (taggedRows f u₀) x dp tp a
  have v := z.visible keep (by omega : k+1 ≤ t) (raw_cov en) spread first rk sym sm eq
  obtain ⟨q,T,C,d⟩ := z.turning keep stop
  have rank : 2*finrank ℝ P ≤ finrank ℝ E := by
    have := z.room.2.2.1
    omega
  exact d.no_sample z.big z.dim z.large (z.later (by omega : k ≤ t)).2.2.1 ord
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) rank fix b₀ tag al.right test e v

end Front
end BGT.Gap.Power.Rotations
