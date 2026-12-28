/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairMerge

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Induct on the dimension along the upper tree. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

theorem Tiers.charge (tiers : Tiers a c₁ q e p σ)
    (lower : ¬ Hit c₁ q h p t₀ A) (miss : ¬ PairHit a Q h p t₀ A)
    (depth : finrank ℝ E ≤ g) (u : Obstruction a t₀ A i s B) :
    TwinCheap s B q r e h p (2*(σ-a.δ i)) := by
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
    refine TwinCheap.combine (η:=2*(σ-a.δ (i+1))) ts f w (by positivity) x y
      (by linarith only [a.error i idx]) ?_ ?_
    · have next := root.child ts.1 ts.2.1 x (by omega) f
      exact ih (by omega) next
    intro v vt vn
    have sub' := vt.trans ts.1
    have next := root.child (M:=B c) (D:=T) sub' vn y (by omega)
      (fun k hk => w k (vt hk))
    exact ih (by omega) next

end

/-! Both searches start from the actual letters of the original family. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

theorem Tiers.test (tiers : Tiers a c₁ q e p σ)
    (lower : ¬ Hit c₁ q h p s B) (miss : ¬ PairHit a Q h p s B)
    (ne : s.Nonempty) (d : z ≤ finrank ℝ E) (upper : finrank ℝ E ≤ n) :
    ∃ t, Shrink s t (2^(6*n*h)) ∧ Gated t B q e h p (2*σ) := by
  by_cases rank : r ≤ finrank ℝ E
  · have u : Obstruction a s B 0 s B := by
      refine ⟨Subset.rfl,ne,rank,by simpa using upper,LinearIsometry.id,LinearIsometry.id,?_⟩
      intro i hi v
      change ‖B i v - B i v‖ ≤ _
      rw [sub_self,norm_zero]
      exact mul_nonneg a.initial (norm_nonneg _)
    obtain ⟨t,k,m⟩ := (tiers.charge lower miss (le_refl _) u).raise
      (show 2*(σ-a.δ 0) ≤ 2*σ by linarith only [a.initial])
    exact ⟨t,raise_cost k (Nat.mul_le_mul_right _
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ upper))),m⟩
  have dim := (lt_of_not_ge rank).le.trans tiers.large
  have tr : Tracks s B B LinearIsometry.id LinearIsometry.id (c₁.δ 0) := by
    intro i hi v
    change ‖B i v - B i v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg c₁.initial (norm_nonneg _)
  have pos : 0 ≤ σ := by
    obtain ⟨u,w⟩ := tiers.lower 0 (by rw [zero_mul]; exact c₁.np)
    linarith only [c₁.initial,u,w]
  obtain ⟨t,k,m,X,f,j,b,c⟩ := tiers.small lower Subset.rfl ne d dim tr
  exact ⟨t,raise_cost k (Nat.mul_le_mul_right _ (by omega)),m,X,f,j,
    fun i hi => (b _ hi).trans (by linarith only [pos]),c⟩

end

end Front
end BGT.Gap.Power.Rotations
