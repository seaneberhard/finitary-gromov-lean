/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SplitPrice
public import PowerGap.VolumeCost
public import PowerGap.Parts

/-! Extracting one large block with no further affordable split. The label embeddings in source and target are recorded on every descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {n h r w i : ℕ}

/-- Numerical requirements only at depths that the rank drops allow. -/
structure Schedule (n h r w : ℕ) where
  ρ : ℕ → ℝ
  δ : ℕ → ℝ
  τ : ℕ → ℝ
  np : 0 < n
  hp : 0 < h
  rp : 0 < r
  room : 64*n^3*w ≤ r*h^2
  initial : 0 ≤ δ 0
  large : ∀ i, i*r < n → 1/10000 ≤ ρ i
  range : ∀ i, i*r < n → 0 ≤ τ i ∧ τ i < 1
  diameter : ∀ i, (i+1)*r < n → ρ (i+1) + 8*τ i ≤ ρ i
  error : ∀ i, (i+1)*r < n → δ i + 2*τ i ≤ δ (i+1)

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}
  (a : Schedule n h r w)

def price (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) (ρ : ℝ) :=
  cost s (fun x => op (U x)) ρ

theorem price_upper (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) {ρ : ℝ} (big : 1/10000 ≤ ρ) :
    price s U ρ ≤ 2^(16*(finrank ℝ E)^2) := by
  have f := small_cost s (fun x => op (U x)) big (fun _ _ => norm_op _)
  rw [BGT.Walks.end_dim] at f
  exact f

def Splits (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∃ t ⊆ s, price s U (a.ρ i) ≤ 2^splitPrice n h r w (finrank ℝ E) * price t U (a.ρ i) ∧
    ∃ b ∈ t, ∃ P : Submodule ℝ E, r ≤ finrank ℝ P ∧ r ≤ finrank ℝ Pᗮ ∧
      Preserves t U (U b) P (a.τ i) ∧ Preserves t U (U b) Pᗮ (a.τ i)

/-- Keep all labels in the original domain, and update the two
isometric embeddings when choosing a summand. -/
def Reached (W : I → (F ≃ₗᵢ[ℝ] F)) (s₀ : Finset I) (i : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E + i*r ≤ n ∧
      Tracks s W U L R (a.δ i) ∧ Dense n h (finrank ℝ E) (price s U (a.ρ i))

def Selected (W : I → (F ≃ₗᵢ[ℝ] F)) (s₀ : Finset I) : Prop :=
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E + i*r ≤ n ∧
      Tracks s W U L R (a.δ i) ∧ Dense n h (finrank ℝ E) (price s U (a.ρ i)) ∧
      h ≤ 32*n*finrank ℝ E ∧ 2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) ∧ ¬ Splits a i s U

theorem next_depth {L R : E →ₗᵢ[ℝ] F}
    (sub : s ⊆ s₀) (space : finrank ℝ E + i*r ≤ n)
    (tracks : Tracks s W U L R (a.δ i))
    (high : Dense n h (finrank ℝ E) (price s U (a.ρ i)))
    (dim : h ≤ 32*n*finrank ℝ E) (step : Splits a i s U) :
    Reached a W s₀ (i+1) := by
  obtain ⟨t,ts,cheap,b,_,P,big,wide,p,q⟩ := step
  have ranks := P.finrank_add_finrank_orthogonal
  have pos := a.rp
  have idx : (i+1)*r < n := by rw [Nat.succ_mul]; omega
  have d := a.diameter i idx
  have e := a.error i idx
  obtain ⟨p0,p1⟩ := a.range i (by rw [Nat.succ_mul] at idx; omega)
  obtain ⟨A,ac⟩ := p.letters p0 p1
  obtain ⟨B,bc⟩ := q.letters p0 p1
  have u := a.large _ idx
  have c : price t U (a.ρ i) ≤ price t A (a.ρ (i+1)) * price t B (a.ρ (i+1)) :=
    join_cost (by positivity) (by linarith) (by linarith) ac bc
  rw [← ranks] at dim
  have fit : (2^splitPrice n h r w (finrank ℝ E))^(2*n^2) ≤ (2:ℕ)^(2*(finrank ℝ P*finrank ℝ Pᗮ)*h) := by
    rw [← ranks]
    exact split_saving a.np dim big wide a.room
  have hi : Dense n h (finrank ℝ P + finrank ℝ Pᗮ) (price s U (a.ρ i)) := by
    rw [ranks]
    exact high
  rcases hi.descend (cheap.trans (Nat.mul_le_mul_left _ c))
      fit with left|right
  · exact ⟨P,inferInstance,inferInstance,inferInstance,t,A,_,_,ts.trans sub,by omega,by rw [Nat.succ_mul]; omega,
      tracks.restrict_block ts ac e,left⟩
  exact ⟨Pᗮ,inferInstance,inferInstance,inferInstance,t,B,_,_,ts.trans sub,by omega,by rw [Nat.succ_mul]; omega,
    tracks.restrict_block ts bc e,right⟩

theorem selection [FiniteDimensional ℝ F] (dim : finrank ℝ F ≤ n)
    (many : 2^h ≤ price s₀ W (a.ρ 0)) : Selected a W s₀ := by
  classical
  have rp := a.rp
  have np := a.np
  have hp := a.hp
  have start : Reached a W s₀ 0 := by
    have pos : 0 < finrank ℝ F := by
      have bound := many.trans (price_upper s₀ W (a.large 0 (by simpa using np)))
      have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
      by_contra! d
      rw [show finrank ℝ F = 0 by omega] at le
      simp at le
      omega
    refine ⟨F,inferInstance,inferInstance,inferInstance,s₀,W,LinearIsometry.id,LinearIsometry.id,Subset.rfl,pos,
      by simpa using dim,?_,dense_start dim many⟩
    intro x _ v
    change ‖W x v - W x v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg a.initial (norm_nonneg v)
  let good := (range (n+1)).filter (Reached a W s₀)
  have seed : good.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩⟩
  obtain ⟨i,hi,last⟩ := exists_max_image _ id seed
  obtain ⟨E,e₁,e₂,e₃,s,U,L,R,sub,pos,space,tracks,high⟩ := (mem_filter.mp hi).2
  have dim' := high.dimension np pos (price_upper s U (a.large i (by omega)))
  refine ⟨i,E,e₁,e₂,e₃,s,U,L,R,sub,pos,space,tracks,high,dim',high.mass dim',?_⟩
  intro cut
  have next := next_depth a sub space tracks high dim' cut
  have bound : i ≤ i*r := Nat.le_mul_of_pos_right _ rp
  have fail := last (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),next⟩)
  exact Nat.not_succ_le_self i fail

end BGT.Gap.Power.Rotations
