/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerCost
public import PowerGap.FrontPairMerge

/-! The lower subdivision applies to the space or to the complement of a large block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

variable {β : ℝ}
omit [Finite I] in
theorem LayerSize.stop (g : LayerSize a Q z e p β σ)
    (miss : LayerBound t₀ A Q q z h p k c β (σ/2))
    (sub : s ⊆ t₀) (ne : s.Nonempty) (d : r ≤ finrank ℝ E) (dim : finrank ℝ E ≤ Q)
    (idx : i*r < n) (tr : Tracks s A B L R (a.δ i)) :
    LayerCost (k+1) c s B q r e h p σ := by
  obtain ⟨lo,hi,cap⟩ := g.upper i idx
  have pos := (a.range i idx).1
  have lift : Tracks s A B L R (β) :=
    fun j hj v => (tr _ hj _).trans
      (mul_le_mul_of_nonneg_right (by linarith only [lo,pos,cap]) (norm_nonneg _))
  obtain ⟨v,w,k⟩ := miss dim sub ne lift
  have u := g.part.trans (g.high.trans d)
  have kd := (k.promote (r:=e) (by have := g.part; omega) le_rfl).layered (by omega)
  exact LayerCost.raise ⟨v,raise_cost w ((Nat.le_add_left _ _).trans
    (layer_cover d le_rfl)),kd⟩ (by linarith only [lo,hi,pos])

omit [Finite I] in
theorem LayerSize.refine_pair [DecidableEq (Rot E)] (g : LayerSize a Q z e p β σ)
    (miss : LayerBound t₀ A Q q z h p k c β (σ/2)) (sub : s ⊆ t₀) (d : r ≤ finrank ℝ E)
    (idx : i*r < n) (tr : Tracks s A B L R (a.δ i))
    (ts : Shrink s t (2^(r*h))) {P : Submodule ℝ E} (dim : finrank ℝ Pᗮ ≤ Q)
    (pos : 0 ≤ η) (fit : 4*η ≤ a.τ i) (u : Preserves t B Z P η)
    (v : Preserves t B Z Pᗮ η) (poor : ¬ RichCorner t B P p (finrank ℝ E*h)) :
    LayerCost (k+1) c s B q r e h p σ := by
  obtain ⟨lo,hi,cap⟩ := g.upper i idx
  have lim := (a.range i idx).2
  obtain ⟨D,x⟩ := u.letters pos (by linarith)
  obtain ⟨T,y⟩ := v.letters pos (by linarith)
  have lift := tr.restrict_block ts.1 y (by linarith only [lo,fit,cap,pos] : a.δ i+2*η ≤ β)
  obtain ⟨w,k,z⟩ := miss dim (ts.1.trans sub) ts.2.1 lift
  have small : finrank ℝ Pᗮ ≤ finrank ℝ E := by have := P.finrank_add_finrank_orthogonal; omega
  have count := g.part.trans (g.high.trans d)
  refine ⟨w,raise_cost (add_cost ts k) (layer_cover d small),?_⟩
  exact Layered.attach (Z:=Z) (D:=D) (T:=T) (by exact_mod_cast g.big) g.tiny
    (fun j hj => x j (k.1 hj)) (fun j hj => y j (k.1 hj))
    (by positivity) (by linarith only [hi,pos,fit]) (by linarith only [hi,pos,fit])
    z (by omega) g.part (fun rich => poor (rich.sub k.1))

theorem LayerSize.branch (u : LayerSize a Q z e p β σ)
    (miss : LayerBound t₀ A Q q z h p k c β (σ/2))
    (sub : s ⊆ t₀) (ne : s.Nonempty) (d : r ≤ finrank ℝ E)
    (idx : i*r < n) (tr : Tracks s A B L R (a.δ i))
    (no : Q < finrank ℝ E → ¬ PairForce s B Q r h p (a.τ i)) :
    LayerCost (k+1) c s B q r e h p σ ∨
    ∃ t, Shrink s t (2^(r*h)) ∧ ∃ b ∈ t, ∃ P : Submodule ℝ E,
      r ≤ finrank ℝ P ∧ r ≤ finrank ℝ Pᗮ ∧ Preserves t B (B b) P (a.τ i) ∧
        Preserves t B (B b) Pᗮ (a.τ i) := by
  by_cases small : finrank ℝ E ≤ Q
  · exact .inl (u.stop miss sub ne d small idx tr)
  by_cases good : Resists s B r h (a.τ i)
  · left
    by_contra hyp
    refine no (lt_of_not_ge small) ⟨good,?_⟩
    intro t ts P dim Z η pos fit x y _
    by_contra poor
    exact hyp (u.refine_pair miss sub d idx tr ts dim pos fit x y poor)
  unfold Resists at good
  push Not at good
  obtain ⟨t,ht,f⟩ := good
  by_cases poor : price t B (1/4000) ≤ 2^(finrank ℝ E*h)
  · obtain ⟨v,g,b⟩ := shrink_cost (R:=B) ht.2.1 (by norm_num : (0:ℝ) ≤ 1/4000) poor
    have pay : r*h+finrank ℝ E*h ≤ layerFee c (finrank ℝ E) r h := by
      rw [← add_mul]
      apply Nat.mul_le_mul_right
      rw [add_mul]
      omega
    have e₀ := u.part.trans (u.high.trans d)
    have pos : 0 ≤ σ := by linarith only [(u.upper i idx).2.1,(a.range i idx).1]
    exact .inl ⟨v,raise_cost (add_cost ht g) pay,(Controlled.stop u.big
      (show e ≤ finrank ℝ E by omega) pos (Or.inr b)).layers le_rfl⟩
  exact .inr ⟨t,ht,f (lt_of_not_ge poor)⟩

end Front
end BGT.Gap.Power.Rotations
