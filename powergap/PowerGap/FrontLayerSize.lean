/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerGrid
public import PowerGap.FrontLayerBudget
public import PowerGap.FrontTwinHit

/-! Slack for repeated changes of block and the transfer between consecutive schedules. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Shape.precise (g : Shape d r a) (b : Base t x) (idx : i*t^r < t^d)
    (enough : j*w+2 ≤ a+(d-r)) (big : 80000 ≤ (duration_p t w j:ℝ)) :
    2*(splitSchedule b g).δ i ≤ (splitSchedule b g).τ i ∧
    (splitSchedule b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹/4096 := by
  have ht := b.big
  have hp : 0 < (duration_p t w j:ℝ) := by linarith
  have lim : (duration_p t w j:ℝ)^2 ≤ tower t (a+(d-r)) := by
    rw [duration_p,Nat.cast_pow,Nat.cast_ofNat,tower,← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    refine (Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right b.pos enough
  have large : 80000 ≤ (duration_p t w j:ℝ)^24 :=
    big.trans (le_self_pow₀ (by linarith only [big]) (by decide))
  refine ⟨(g.ratio b i).1,(g.end b idx (by positivity) lim).trans ?_⟩
  rw [← pow_mul,mul_comm (2:ℕ) 24,pow_mul]
  let z := (duration_p t w j:ℝ)^24
  have zp : 0 < z := by unfold z; positivity
  change (z^2)⁻¹/4 ≤ z⁻¹/4096
  have zl : 80000 ≤ z := large
  field_simp
  linarith only [zl]

variable {a' r' d' e' : ℕ}

theorem Shape.next_size (g : Shape d r a) (y : Shape d' r' a') (b : Base t x)
    (big : 80000 ≤ (duration_p t w j:ℝ)) (enough : j*w+2 ≤ a+(d-r))
    (ratio : a'+(d'-r')+2 ≤ a+(d-r))
    (hi : z ≤ r) (lo : r ≤ d') (part : e'+1 ≤ z)
    (cap : σ ≤ ((duration_p t w j:ℝ)^24)⁻¹)
    (fit : ((duration_p t w j:ℝ)^24)⁻¹ ≤ 1024*σ) :
    LayerSize (splitSchedule b g) (t^d') (t^z) (t^e') (duration_p t w j)
      ((splitSchedule b y).δ 0) σ := by
  have ht := b.big
  have tp := b.pos
  refine ⟨by exact_mod_cast big,cap,Nat.pow_le_pow_right tp hi,Nat.pow_le_pow_right tp lo,
    ?_,by positivity,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp part))
  intro i idx
  obtain ⟨u,v⟩ := g.precise b idx enough big
  refine ⟨u,by linarith only [v,fit],?_⟩
  let h := a+(d-r)
  have start := y.start (i:=0) (h:=h) b ratio
  have w := g.end b idx (tower_pos t h) le_rfl
  have pos := tower_pos t h
  have le : tower t h ≤ (tower t h)^24 := le_self_pow₀ (tower_one _ _) (by decide)
  have small := (inv_le_inv₀ (by positivity) pos).mpr le
  exact le_trans (by linarith only [w,small,inv_nonneg.mpr pos.le]) start

end Front
end BGT.Gap.Power.Rotations
