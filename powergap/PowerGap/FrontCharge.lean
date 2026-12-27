/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontForce

/-! Following the complete tree when every tested block fails. -/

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

omit [Finite I] in
theorem Cheap.combine {P : Submodule ℝ E} {D : I → Rot P} {T : I → Rot Pᗮ}
    (ts : Shrink s t (2^(r*h))) {M : Rot E}
    (a : Follows t B M P D δ) (b : Follows t B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : r ≤ finrank ℝ P) (y : r ≤ finrank ℝ Pᗮ) (fit : 2*δ+η ≤ ρ)
    (left : Cheap t D q r h p η)
    (right : ∀ v ⊆ t, v.Nonempty → Cheap v T q r h p η) :
    Cheap s B q r h p ρ := by
  obtain ⟨v,u,w⟩ := left
  obtain ⟨z,k,o⟩ := right v u.1 u.2.1
  have f := add_cost (add_cost ts u) k
  rw [fork_fee x y,P.finrank_add_finrank_orthogonal] at f
  have sub := k.1.trans u.1
  exact ⟨z,f,Controlled.merge (M:=M) (fun i hi => a i (sub hi))
    (fun i hi => b i (sub hi)) pos (w.sub k.1) o fit⟩

theorem charge_all
    (miss : ¬ Hit a q h p t₀ A) (big : 80000 ≤ p) (cap : ∀ i, i*r < n → 2*a.δ i ≤ a.τ i ∧ a.τ i ≤ σ)
    (depth : finrank ℝ E ≤ g) (u : Obstruction a t₀ A i s B) :
    Cheap s B q r h p (2*(σ-a.δ i)) := by
  induction g generalizing E s i with
  | zero =>
    have v := u.2.2.1
    have e := a.rp
    omega
  | succ g ih =>
    obtain ⟨sub,ne,b,d,L,R,tr⟩ := u
    have rp := a.rp
    have stage : i*r < n := by omega
    obtain ⟨dd,ff⟩ := cap i stage
    have pos : a.δ i ≤ σ := by linarith only [dd,ff,(a.range i stage).1]
    have no : q < finrank ℝ E → ¬ Force s B q r h p (a.τ i) :=
      fun dim z => miss ⟨i,E,inferInstance,inferInstance,inferInstance,s,B,L,R,
        sub,ne,dim,d,tr,z⟩
    rcases affordable_or_split big (by linarith only [dd,ff] : a.τ i ≤ 2*(σ-a.δ i)) ne b (by linarith only [pos] : 0 ≤ 2*(σ-a.δ i)) no with
      finish | ⟨t,ts,c,_,P,x,y,u₁,u₂⟩
    · exact finish
    have root : Obstruction a t₀ A i s B := ⟨sub,ne,b,d,L,R,tr⟩
    have rank := P.finrank_add_finrank_orthogonal
    have idx : (i+1)*r < n := by rw [Nat.succ_mul]; omega
    obtain ⟨small,tiny⟩ := a.range _ stage
    obtain ⟨D,f⟩ := u₁.letters small tiny
    obtain ⟨T,w⟩ := u₂.letters small tiny
    refine Cheap.combine (η:=2*(σ-a.δ (i+1))) ts f w (by positivity) x y
      (by linarith only [a.error i idx]) ?_ ?_
    · have next := root.child ts.1 ts.2.1 x (by omega) f
      exact ih (by omega) next
    intro v vt vn
    have sub' := vt.trans ts.1
    have next := root.child (M:=B c) (D:=T) sub' vn y (by omega)
      (fun k hk => w k (vt hk))
    exact ih (by omega) next

omit [Finite I] [FiniteDimensional ℝ E] in
theorem Cheap.raise (v : Cheap s B q r h p δ) (e : δ ≤ η) :
    Cheap s B q r h p η := by
  obtain ⟨t,k,m,Z,f,num,close,small⟩ := v
  exact ⟨t,k,m,Z,f,num,fun i hi => (close i hi).trans e,small⟩

theorem test_all (ne : s.Nonempty) (lower : r ≤ finrank ℝ E)
    (upper : finrank ℝ E ≤ n) (big : 80000 ≤ p) (cap : ∀ i, i*r < n → 2*a.δ i ≤ a.τ i ∧ a.τ i ≤ σ) :
    Hit a q h p s B ∨ Cheap s B q r h p (2*σ) := by
  by_cases ok : Hit a q h p s B
  · exact .inl ok
  right
  have u : Obstruction a s B 0 s B := by
    refine ⟨Subset.rfl,ne,lower,by simpa using upper,LinearIsometry.id,LinearIsometry.id,?_⟩
    intro i hi v
    change ‖B i v - B i v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg a.initial (norm_nonneg _)
  exact (charge_all ok big cap (le_refl _) u).raise (by linarith only [a.initial])


end Front
end BGT.Gap.Power.Rotations
