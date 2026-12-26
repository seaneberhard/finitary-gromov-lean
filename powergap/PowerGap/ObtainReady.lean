/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LongerChoice
public import PowerGap.RankStop
public import PowerGap.SmallInitial
public import PowerGap.SecondReady

/-! One obstruction for the two ranges, with the same cap on relative words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.ready (a : SecondBlock big i r ρ s A)
    (scale : Sketch.divisorBase ≤ t) : ReadyBlock t := by
  classical
  have tp : 0 < t := by omega
  have high := Sketch.longer_eliminate a scale
  obtain ⟨h,E,e₁,e₂,e₃,u,B,L,R,J,K,b⟩ :=
    scalar_block a.stable (a.room high) (blockStages r big a.dim a.index)
  obtain ⟨rank,reserve,allow⟩ := a.remaining high b.stage b.rank
  have out := a.mass high b.toRetained
  have size := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t^3013194 ≤ finrank ℝ F*t^1506597 from
      (pow_add t 1506597 1506597).le.trans (Nat.mul_le_mul_right _ a.rank))).trans out
  have inc := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  have bits := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ inc)).trans out
  have ne : u.Nonempty := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^3013194)).trans_le
    (size.trans (cost_le_card _ _ _)))
  refine ⟨big,I,E,_,e₁,e₂,e₃,_,i,h,u,B,J,K,scale,a.index,b.stage,inc.trans a.dim,
    rank,reserve,size,bits,b.units,b.left,b.right,?_,
    a.control.adjust b.sub b.track⟩
  intro f cost
  exact ((b.cells a.stable (a.room high) ne).widen allow) f
    (cost.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (cell_mono inc))))

omit [DecidableEq (Rot F)] in
theorem no_ready {m : ℕ} (big : 6000001 ≤ t) (scale : Sketch.divisorBase ≤ t) (h : ¬ ReadyBlock t) :
    Sketch.ReserveExpansion (t^4552201) (t^4602702) (t^4515693) (t^743375) (t^699680) (t^594723) (t^725041) (outer big) (t^1504549) t (stageCount t) blockRank (2^(t^1506575)) (t^4506604) m := by
  intro I E f e₁ e₂ e₃ d i s U _ dim _ idx bits dens _ keep stop
  by_contra! no
  have ctrl : Pressure big i s U 2 := by
    intro q len u sub sep
    exact le_of_not_gt fun large => by
      obtain ⟨X,hx,Y,hy,ne,small⟩ := no q len u sub large
      exact (sep X hx Y hy ne).not_ge small
  have a := rank_stop dim idx bits dens keep stop ctrl
  exact h (a.ready scale)

omit [DecidableEq (Rot F)] in
theorem pack_ready {Q : ℕ} (base : Sketch.divisorBase ≤ Q)
    (exclude : ∀ u, Q ≤ u → ¬ ReadyBlock u) : Sketch.PackingRange Q := by
  intro T lo t le
  have high := Sketch.divisorBase_three.trans base
  have b : 6000001 ≤ T := by omega
  intro F _ _ _ _ W B
  exact Sketch.rank_scale (m := T^3000000) (Nat.pow_le_pow_right (by omega) (by decide)) b le
    (Sketch.initial_cover (base.trans lo) b le)
    (no_ready (b.trans le) ((base.trans lo).trans le) (exclude t (lo.trans le))) W B

theorem from_ready (h : ∀ᶠ t : ℕ in atTop, ¬ ReadyBlock t) : RotationSaving := by
  apply OneParameter.saving
  obtain ⟨T,H⟩ := eventually_atTop.1 h
  let Q := max T Sketch.divisorBase
  have hQ : Sketch.divisorBase ≤ Q := le_max_right _ _
  have step := pack_ready hQ (fun t ht => H t ((le_max_left _ _).trans ht))
  refine ⟨Q,?_⟩
  intro t ht E _ _ _ _ W B
  have tp := (Sketch.divisorBase_three.trans hQ).trans ht
  exact packing_mono
    (step.rotation (Sketch.divisorBase_three.trans hQ) ht) (by positivity)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 1506600 ≤ 1515000))) le_rfl
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 4506600 ≤ 4515000))) W B

universe u

theorem ready_obstruction
    (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, ReadyBlock t :=
  fun h => bad (gain_of_rotations (from_ready h))

end BGT.Gap.Power.Rotations
