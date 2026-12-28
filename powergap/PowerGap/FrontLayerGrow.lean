/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerBranch
public import PowerGap.FrontPairTest

/-! Uniform induction through a further scale, including dimensions below the new cutoff. -/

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

theorem LayerSize.charge (tiers : LayerSize a Q z e p β σ)
    (lower : LayerBound t₀ A Q q z h p k c β (σ/2)) (miss : ¬ PairHit a Q h p t₀ A)
    (depth : finrank ℝ E ≤ g) (u : Obstruction a t₀ A i s B) :
    LayerCost (k+1) c s B q r e h p (2*(σ-a.δ i)) := by
  induction g generalizing E s i with
  | zero =>
    have v := u.2.2.1
    have e := a.rp
    omega
  | succ g ih =>
    obtain ⟨sub,ne,b,d,L,R,tr⟩ := u
    have rp := a.rp
    have stage : i*r < n := by omega
    obtain ⟨dd,ff,_⟩ := tiers.upper i stage
    have no : Q < finrank ℝ E → ¬ PairForce s B Q r h p (a.τ i) :=
      fun dim w => miss ⟨i,E,inferInstance,inferInstance,inferInstance,s,B,L,R,
        sub,ne,dim,d,tr,w⟩
    rcases tiers.branch lower sub ne b stage tr no with
      finish | ⟨t,ts,c,_,P,x,y,u₁,u₂⟩
    · exact finish.raise (by linarith only [dd,ff,(a.range i stage).1])
    have root : Obstruction a t₀ A i s B := ⟨sub,ne,b,d,L,R,tr⟩
    have rank := P.finrank_add_finrank_orthogonal
    have idx : (i+1)*r < n := by rw [Nat.succ_mul]; omega
    obtain ⟨small,tiny⟩ := a.range _ stage
    obtain ⟨D,f⟩ := u₁.letters small tiny
    obtain ⟨T,w⟩ := u₂.letters small tiny
    refine LayerCost.combine (η:=2*(σ-a.δ (i+1))) ts f w (by positivity) x y
      (by linarith only [a.error i idx]) ?_ ?_
    · have next := root.child ts.1 ts.2.1 x (by omega) f
      exact ih (by omega) next
    intro v vt vn
    have sub' := vt.trans ts.1
    have next := root.child (M:=B c) (D:=T) sub' vn y (by omega)
      (fun k hk => w k (vt hk))
    exact ih (by omega) next

theorem LayerSize.grow (tiers : LayerSize a Q z e p β σ)
    (lower : LayerBound t₀ A Q q z h p k c β (σ/2)) (miss : ¬ PairHit a Q h p t₀ A) :
    LayerBound t₀ A n q e h p (k+1) (c+3) (a.δ 0) (2*σ) := by
  intro E _ _ _ s B L R d sub ne tr
  by_cases rank : r ≤ finrank ℝ E
  · have u : Obstruction a t₀ A 0 s B :=
      ⟨sub,ne,rank,by simpa only [zero_mul,add_zero] using d,L,R,tr⟩
    obtain ⟨v,k₀,m⟩ := (tiers.charge lower miss le_rfl u).raise
      (show 2*(σ-a.δ 0) ≤ 2*σ by linarith only [a.initial])
    exact ⟨v,raise_cost k₀ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),m.panel⟩
  obtain ⟨u,w,h'⟩ := tiers.upper 0 (by rw [zero_mul]; exact a.np)
  have lo := (lt_of_not_ge rank).le.trans tiers.large
  have lift : Tracks s A B L R β :=
    fun j hj v => (tr _ hj _).trans
      (mul_le_mul_of_nonneg_right (by linarith only [a.initial,u,h']) (norm_nonneg _))
  obtain ⟨v,k₀,m⟩ := lower lo sub ne lift
  exact ⟨v,raise_cost k₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))),
    m.promote (by have := tiers.part; omega) (by linarith only [w,u,a.initial])⟩

end Front
end BGT.Gap.Power.Rotations
