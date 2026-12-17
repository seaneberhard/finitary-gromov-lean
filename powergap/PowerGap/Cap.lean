/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MassMargin

/-! Transfer upper packing bounds between labelled families with different source and target embeddings. No extra word length is needed for the passage to relatives. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {I F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s u : Finset I}
  {A : I → Rot F} {B : I → Rot E} {L R : E →ₗᵢ[ℝ] F}
  {X Y : Rot E} {W Z : Rot F} {δ η ρ : ℝ} {q : ℕ}

theorem Shadows.pullback (a : Shadows L W X δ) (b : Shadows L Z Y δ)
    (dp : 0 ≤ δ) (rp : 0 ≤ ρ) (near : ‖op W-op Z‖ ≤ ρ) : ‖op X-op Y‖ ≤ 2*δ+ρ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := three_distances (L (X v)) (L (Y v)) (W (L v)) (Z (L v))
  rw [← map_sub L,L.norm_map,norm_sub_rev (L _),norm_sub_rev (L _)] at h
  have k := component_near near (L v)
  rw [L.norm_map] at k
  exact h.trans ((add_le_add (add_le_add (a v) k) (b v)).trans_eq (by ring))

variable [DecidableEq (Rot E)] [DecidableEq (Rot F)]

theorem Tracks.lift_relative (a : Tracks u A B L R δ) (sub : u ⊆ s)
    (mem : X ∈ (relatives u B)^q) :
    ∃ W ∈ (relatives s A)^q, Shadows L W X (2*(q:ℝ)*δ) := by
  induction q generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at mem
    refine ⟨1,by simp,?_⟩
    intro v
    rw [mem]
    change ‖L v-L v‖ ≤ _
    simp
  | succ q ih =>
    rw [pow_succ] at mem
    obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_mul.mp mem
    obtain ⟨W,hw,t⟩ := ih hy
    obtain ⟨i,x,j,y,rfl⟩ := unpack hz
    have k : Shadows L ((A i)⁻¹*A j) ((B i)⁻¹*B j) (2*δ) := track_pair a x y
    refine ⟨W*((A i)⁻¹*A j),?_,?_⟩
    · rw [pow_succ]
      exact mem_mul.mpr ⟨W,hw,_,mem_image.mpr
        ⟨(i,j),mem_product.mpr ⟨sub x,sub y⟩,rfl⟩,rfl⟩
    rw [Nat.cast_succ,show 2*((q:ℝ)+1)*δ = 2*δ + 2*(q:ℝ)*δ by ring]
    exact t.mul k

def Cap (s : Finset I) (A : I → Rot F) (q N : ℕ) (ρ : ℝ) : Prop :=
  ∀ v ⊆ (relatives s A)^q,
    (∀ X ∈ v, ∀ Y ∈ v, X ≠ Y → ρ < ‖op X-op Y‖) → v.card ≤ N

theorem Cap.pullback {N : ℕ} (cap : Cap s A q N ρ) (a : Tracks u A B L R δ)
    (sub : u ⊆ s) (dp : 0 ≤ δ) (rp : 0 ≤ ρ) (fit : 2*(2*(q:ℝ)*δ)+ρ ≤ η) :
    Cap u B q N η := by
  intro v valid sep
  have ex (X : Rot E) : ∃ W : Rot F, X ∈ v →
      W ∈ (relatives s A)^q ∧ Shadows L W X (2*(q:ℝ)*δ) := by
    by_cases hx : X ∈ v
    · obtain ⟨W,c⟩ := a.lift_relative sub (valid hx)
      exact ⟨W,fun _ => c⟩
    exact ⟨1,fun x => (hx x).elim⟩
  choose f hf using ex
  have far (X) (x : X ∈ v) (Y) (y : Y ∈ v) (ne : X ≠ Y) :
      ρ < ‖op (f X)-op (f Y)‖ := by
    by_contra! near
    exact (sep _ x _ y ne).not_ge (((hf _ x).2.pullback (hf _ y).2 (by positivity) rp near).trans fit)
  have inj : Set.InjOn f (v : Set (Rot E)) := by
    intro X x Y y eq
    by_contra ne
    have o := far _ x _ y ne
    rw [eq,sub_self,norm_zero] at o
    exact rp.not_gt o
  rw [← card_image_of_injOn inj]
  apply cap
  · intro W hw
    obtain ⟨X,x,rfl⟩ := mem_image.mp hw
    exact (hf _ x).1
  intro W hw Z hz ne
  obtain ⟨X,x,rfl⟩ := mem_image.mp hw
  obtain ⟨Y,y,rfl⟩ := mem_image.mp hz
  exact far _ x _ y (fun e => ne (congrArg _ e))

end BGT.Gap.Power.Rotations
