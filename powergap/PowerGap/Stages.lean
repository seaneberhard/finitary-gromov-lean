/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Adjust

/-! Parameters for extending a scalar list. A retained family carries the two original embeddings, with a uniform price and codimension budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u v : Finset I} {A : I → Rot F} {B : I → Rot E}
  {w r h : ℕ} {ρ τ : ℝ} {L R : E →ₗᵢ[ℝ] F}

/-- Three tests. Only the first two may require a new subspace. -/
structure Stages (n r : ℕ) (τ : ℝ) where
  g : ℝ
  error : ℝ
  track : ℕ → ℝ
  test : ℕ → ℝ
  rp : 0 < r
  gp : 0 < g
  small : g ≤ 1
  ep : ∀ h ≤ 2, 0 ≤ test h
  dp : ∀ h ≤ 2, 0 ≤ track h
  gap : ∀ d ≤ n, (d:ℝ)*g ≤ error
  root : ∀ d ≤ n, √((d:ℝ)*g) ≤ error
  fit : ∀ h ≤ 2, ∀ d ≤ n, cutError d g (test h) + 4*track h ≤ τ
  room : ∀ h < 2, ∀ d ≤ n, correctionCost d g (test h) ≤ 1/2
  next : ∀ h < 2, ∀ d ≤ n, track h + 2*correctionCost d g (test h) ≤ track (h+1)

structure Retained (s : Finset I) (A : I → Rot F) (w : ℕ) (ρ : ℝ) {r : ℕ} {τ : ℝ}
    (p : Stages (finrank ℝ F) r τ) (h : ℕ)
    (u : Finset I) (B : I → Rot E) (L R : E →ₗᵢ[ℝ] F) : Prop where
  stage : h ≤ 2
  sub : u ⊆ s
  price_ok : price s A ρ ≤ 2^(h*w) * price u A ρ
  rank : finrank ℝ F ≤ finrank ℝ E + h*r
  track : Tracks u A B L R (p.track h)

variable {p : Stages (finrank ℝ F) r τ}

omit [Finite I] [FiniteDimensional ℝ E] in
theorem Central.rebase {J : E →L[ℝ] E} {b : I} (a : Central u B J)
    (sub : v ⊆ u) (base : b ∈ v) : Central v (fun i => (B b)⁻¹*B i) J := by
  have e : J*op (B b)⁻¹ = op (B b)⁻¹*J := by
    calc
      _ = op (B b)⁻¹ * (op (B b)*J) * op (B b)⁻¹ := by
        rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
      _ = _ := by
        rw [← a _ (sub base),mul_assoc,mul_assoc J,← map_mul,mul_inv_cancel,map_one,mul_one]
  intro i hi
  rw [map_mul,← mul_assoc,e,mul_assoc,a i (sub hi),mul_assoc]

omit [FiniteDimensional ℝ F] in
theorem retain_start (s : Finset I) (A : I → Rot F) (w : ℕ) (ρ : ℝ)
    (p : Stages (finrank ℝ F) r τ) :
    Retained s A w ρ p 0 s A (LinearIsometry.id) (LinearIsometry.id) := by
  refine ⟨by decide,Subset.rfl,by simp,by simp,fun i _ v => ?_⟩
  change ‖A i v-A i v‖ ≤ _
  rw [sub_self,norm_zero]
  exact mul_nonneg (p.dp 0 (by decide)) (norm_nonneg _)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem Retained.afford (a : Retained s A w ρ p h u B L R)
    (keep : price u A ρ ≤ 2^w * price v A ρ) :
    price s A ρ ≤ 2^((h+1)*w)*price v A ρ := by
  rw [add_mul,one_mul,pow_add,mul_assoc]
  exact a.price_ok.trans (Nat.mul_le_mul_left _ keep)

theorem Retained.test {b : I} (a : Retained s A w ρ p h u B L R)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (dim : 3*r ≤ finrank ℝ F)
    (sub : v ⊆ u) (keep : price u A ρ ≤ 2^w * price v A ρ) (base : b ∈ v) :
    ScalarTest v (fun i => (B b)⁻¹*B i) r (τ-4*p.track h) (p.test h) p.g p.error := by
  have room := a.stage
  have d := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  have use := (a.afford keep).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (by omega : h+1 ≤ 3))))
  refine ⟨stable.block (sub.trans a.sub) use base (fun i hi => a.track _ (sub hi))
    (p.dp _ room),p.rp,?_,p.ep _ room,p.gp,p.small,
    le_sub_iff_add_le.mpr (p.fit _ room _ d),p.gap _ d,p.root _ d⟩
  have k := a.rank
  have m := Nat.mul_le_mul_right r room
  omega

theorem Retained.extend {b : I} {P : Submodule ℝ E} {J : E →L[ℝ] E}
    (a : Retained s A w ρ p h u B L R) (more : h < 2)
    (sub : v ⊆ u) (keep : price u A ρ ≤ 2^w*price v A ρ)
    (j : Extension v (fun i => (B b)⁻¹*B i) r p.g (p.test h) P J) :
    ∃ (C : I → Rot P) (L' R' : P →ₗᵢ[ℝ] F),
      Retained s A w ρ p (h+1) v C L' R' ∧
      Central v C (compress P J) ∧
      ∀ K : E →L[ℝ] E, Imaginary K → P.starProjection*K = K*P.starProjection →
        J*K = -(K*J) → Central v (fun i => (B b)⁻¹*B i) K →
          Central v C (compress P K) := by
  have d := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  obtain ⟨C,t,c,extra⟩ := j.adjust (p.room _ more _ d)
  have f : Follows v B (B b) P C (2*correctionCost (finrank ℝ E) p.g (p.test h)) := by
    intro i hi y
    rw [← (B b).symm.norm_map,map_sub,(B b).symm_apply_apply]
    exact t _ hi y
  refine ⟨C,_,_,⟨more,sub.trans a.sub,a.afford keep,?_,
    a.track.restrict_block sub f (p.next _ more _ d)⟩,c,extra⟩
  have x := j.small
  have y := P.finrank_add_finrank_orthogonal
  have z := a.rank
  rw [add_mul,one_mul]
  omega

end BGT.Gap.Power.Rotations
