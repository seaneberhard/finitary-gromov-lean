/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGrowingSum

/-! The growing-order exclusion on a common pair of aligned spaces. -/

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


variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}



variable [Finite I] {z₁ : Finset D₀}

theorem Selected.high_residual (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (ord : Fintype.card Ω ≤ t^13350000) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) (rankTime t k η i) := by
  intro T en flat defect move
  by_contra! h
  obtain ⟨x,l,su,f,m,w⟩ := d.joint_tensor z ord h.le en flat defect move
  obtain ⟨pos,pa,ta,ti,cl⟩ := d.time_cost z (by omega)
  have tp := z.room.1
  have big := z.big
  have bound := mul_le_mul_of_nonneg_right
    (tower_big (by omega : 6000001 ≤ t) 20 (by decide)) pos
  have m₁ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      tower t 20*rankTime t k η i by linarith only [bound,pos])
  have m₂ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      pairScale t * rankTime t k η i by
    linarith only [pos,mul_le_mul_of_nonneg_right (pair_room z.big).1 pos])
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have test := d.many_tests z stop ext fix al norm
    (fun V hv => scalar_motion b₀ x (rowBasis Ω D₀) V _ (m₁ V hv))
  have up := z.growing_sum d.field ext.field al g (extra_count tp ext.added) ord l su f test
  have first := m₂.relax (pa.trans (ta.trans (ti.trans cl)))
  obtain ⟨pad,fee,_⟩ := growing_probes z.big ord
  exact (z.sign_criterion (d.keep tp le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    (pow_pos tp _) (Nat.pow_le_pow_right tp (by decide)) fee pad ext.rank
    (fun V hv => (fix V hv).trans (ti.trans cl)) al l w (first.first l) first.tracks).not_ge up


end Front
end BGT.Gap.Power.Rotations
