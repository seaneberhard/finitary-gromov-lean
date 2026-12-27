/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBoth

/-! If no robust block exists, implement the entire splitting tree at a linear aggregate fee. -/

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
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

theorem cascade
    (miss : ¬ Success a q h t₀ A) (cap : ∀ i, i*r < n → a.δ i ≤ σ)
    (depth : finrank ℝ E ≤ g) (u : Obstruction a t₀ A i s B) :
    Closed s B q r h (2*(σ-a.δ i)) := by
  induction g generalizing E s i with
  | zero =>
    have v := u.2.2.1
    have e := a.rp
    omega
  | succ g ih =>
    obtain ⟨sub,ne,b,d,L,R,tr⟩ := u
    have p := a.rp
    have stage : i*r < n := by omega
    have pos := cap i stage
    have no : q < finrank ℝ E → ¬ Resists s B r h (a.τ i) :=
      fun dim z => miss ⟨i,E,inferInstance,inferInstance,inferInstance,s,B,L,R,
        sub,ne,dim,d,tr,z⟩
    rcases stop_or_split ne b (by linarith only [pos] : 0 ≤ 2*(σ-a.δ i)) no with
      finish | ⟨t,ts,c,_,P,x,y,u₁,u₂⟩
    · exact finish
    have root : Obstruction a t₀ A i s B := ⟨sub,ne,b,d,L,R,tr⟩
    have rank := P.finrank_add_finrank_orthogonal
    have idx : (i+1)*r < n := by rw [Nat.succ_mul]; omega
    obtain ⟨small,tiny⟩ := a.range _ stage
    obtain ⟨D,f⟩ := u₁.letters small tiny
    obtain ⟨T,w⟩ := u₂.letters small tiny
    refine Closed.combine (η:=2*(σ-a.δ (i+1))) ts f w (by positivity) x y
      (by linarith only [a.error i idx]) ?_ ?_
    · have next := root.child ts.1 ts.2.1 x (by omega) f
      exact ih (by omega) next
    intro v vt vn
    have sub' := vt.trans ts.1
    have next := root.child (M:=B c) (D:=T) sub' vn y (by omega)
      (fun k hk => w k (vt hk))
    exact ih (by omega) next

end Front
end BGT.Gap.Power.Rotations
