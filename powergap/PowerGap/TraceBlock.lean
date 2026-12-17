/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Selection
public import PowerGap.TraceProducts

/-! Lifting relative words to the original rotations. The two embeddings cancel in the middle of each relative letter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {δ η : ℝ} {p q : ℕ}
  {L R : E →ₗᵢ[ℝ] F}
  {W : I → (F ≃ₗᵢ[ℝ] F)} {U : I → (E ≃ₗᵢ[ℝ] E)}
  {s : Finset I} {x y : I}

theorem track_pair (h : Tracks s W U L R δ) (hx : x ∈ s) (hy : y ∈ s) (v : E) :
    ‖((W x)⁻¹ * W y) (L v) - L (((U x)⁻¹ * U y) v)‖ ≤ 2*δ*‖v‖ := by
  let u := (U x).symm (U y v)
  change ‖(W x).symm (W y (L v)) - L u‖ ≤ _
  rw [← (W x).norm_map,map_sub,(W x).apply_symm_apply]
  have a := h x hx u
  have eu : U x u = U y v := (U x).apply_symm_apply _
  have un : ‖u‖ = ‖v‖ := ((U x).symm.norm_map _).trans ((U y).norm_map _)
  rw [eu,un,norm_sub_rev] at a
  rw [← sub_add_sub_cancel _ (R (U y v)),two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h y hy v) a)

variable [DecidableEq (E ≃ₗᵢ[ℝ] E)] [DecidableEq (F ≃ₗᵢ[ℝ] F)]
  {A : Finset (F ≃ₗᵢ[ℝ] F)}

def relatives (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) : Finset (E ≃ₗᵢ[ℝ] E) :=
  (s ×ˢ s).image fun a => (U a.1)⁻¹ * U a.2

omit [DecidableEq (F ≃ₗᵢ[ℝ] F)] in
theorem unpack {X : E ≃ₗᵢ[ℝ] E} (h : X ∈ relatives s U) :
    ∃ x ∈ s, ∃ y ∈ s, X = (U x)⁻¹ * U y := by
  obtain ⟨⟨x,y⟩,mem,e⟩ := mem_image.mp h
  exact ⟨x,(mem_product.mp mem).1,y,(mem_product.mp mem).2,e.symm⟩

omit [DecidableEq (F ≃ₗᵢ[ℝ] F)] in
theorem relative_symmetric (ne : s.Nonempty) :
    symmetric (relatives s U) = relatives s U := by
  refine Subset.antisymm ?_ (fun x h => mem_insert_of_mem (mem_union_left _ h))
  intro X hx
  rcases mem_insert.mp hx with rfl|h
  · obtain ⟨x,hx⟩ := ne
    exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,inv_mul_cancel _⟩
  rcases mem_union.mp h with h|h
  · exact h
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_inv.mp h
  obtain ⟨x,hx',y,hy',rfl⟩ := unpack hy
  rw [mul_inv_rev,inv_inv]
  exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy',hx'⟩,rfl⟩

theorem lift_word (h : Tracks s W U L R δ) (inA : ∀ x ∈ s, W x ∈ A)
    {X : E ≃ₗᵢ[ℝ] E} (mem : X ∈ (relatives s U)^q) :
    ∃ Y ∈ (symmetric A)^(2*q), ∀ v : E,
      ‖Y (L v) - L (X v)‖ ≤ (2*(q:ℝ)*δ)*‖v‖ := by
  induction q generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at mem
    refine ⟨1,by simp,?_⟩
    intro v
    rw [mem]
    change ‖L v - L v‖ ≤ _
    simp
  | succ q ih =>
    rw [pow_succ] at mem
    obtain ⟨Z,hz,T,ht,rfl⟩ := mem_mul.mp mem
    obtain ⟨Y,hy,near⟩ := ih hz
    obtain ⟨x,hx,y,hy',rfl⟩ := unpack ht
    have mx : (W x)⁻¹ ∈ symmetric A := mem_insert_of_mem (mem_union_right _
      (Finset.mem_inv.mpr ⟨_,inA x hx,rfl⟩))
    have my : W y ∈ symmetric A := mem_insert_of_mem (mem_union_left _ (inA y hy'))
    have m : (W x)⁻¹ * W y ∈ symmetric A ^ 2 := by
      rw [sq]
      exact mem_mul.mpr ⟨_,mx,_,my,rfl⟩
    refine ⟨Y*((W x)⁻¹ * W y),?_,?_⟩
    · rw [Nat.mul_succ,pow_add]
      exact mem_mul.mpr ⟨Y,hy,_,m,rfl⟩
    intro v
    let a := (U x)⁻¹ * U y
    let b := (W x)⁻¹ * W y
    change ‖Y (b (L v)) - L (Z (a v))‖ ≤ _
    rw [← sub_add_sub_cancel _ (Y (L (a v)))]
    refine (norm_add_le _ _).trans ?_
    rw [← map_sub,Y.norm_map]
    have e := near (a v)
    rw [a.norm_map] at e
    exact (add_le_add (track_pair h hx hy' v) e).trans_eq (by push_cast; ring)

variable {B : Finset (F →L[ℝ] F)}

theorem map_cover (h : Tracks s W U L R δ) (inA : ∀ x ∈ s, W x ∈ A)
    (room : 2*q ≤ p) (cover : ∀ Y ∈ (symmetric A)^p, ∃ C ∈ B, ‖op Y - C‖ ≤ η)
    {X : E ≃ₗᵢ[ℝ] E} (mem : X ∈ (relatives s U)^q) :
    ∃ C ∈ B, ∀ v : E, ‖L (X v) - C (L v)‖ ≤ (2*(q:ℝ)*δ+η)*‖v‖ := by
  obtain ⟨Y,hy,bound⟩ := lift_word h inA mem
  have unit : 1 ∈ symmetric A := mem_insert_self _ _
  obtain ⟨C,hc,near⟩ := cover _ (pow_subset_pow_right unit room hy)
  refine ⟨C,hc,fun v => ?_⟩
  have le := ((op Y-C).le_opNorm (L v)).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  rw [L.norm_map] at le
  rw [← sub_add_sub_cancel _ (Y (L v)),add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ le)
  rw [norm_sub_rev]
  exact bound v

omit [DecidableEq (F ≃ₗᵢ[ℝ] F)] [DecidableEq (E ≃ₗᵢ[ℝ] E)] in
theorem shared_center {C : F →L[ℝ] F} {X Y : E ≃ₗᵢ[ℝ] E} (p : 0 ≤ η)
    (a : ∀ v : E, ‖L (X v)-C (L v)‖ ≤ η*‖v‖)
    (b : ∀ v : E, ‖L (Y v)-C (L v)‖ ≤ η*‖v‖) : ‖op X-op Y‖ ≤ 2*η := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [← L.norm_map,sub_apply,op_apply,op_apply,map_sub,← sub_add_sub_cancel _ (C (L v)),
    two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (a v) ?_)
  rw [norm_sub_rev]
  exact b v

theorem packing_lift (h : Tracks s W U L R δ) (inA : ∀ x ∈ s, W x ∈ A)
    (room : 2*q ≤ p) (cover : ∀ Y ∈ (symmetric A)^p, ∃ C ∈ B, ‖op Y - C‖ ≤ η)
    (pos : 0 ≤ 2*(q:ℝ)*δ+η) (t : Finset (E ≃ₗᵢ[ℝ] E)) (sub : t ⊆ (relatives s U)^q)
    (sep : ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y → 2*(2*(q:ℝ)*δ+η) < ‖op X-op Y‖) :
    t.card ≤ B.card := by
  classical
  have ex (X : E ≃ₗᵢ[ℝ] E) : ∃ C : F →L[ℝ] F, X ∈ t → C ∈ B ∧
      ∀ v : E, ‖L (X v) - C (L v)‖ ≤ (2*(q:ℝ)*δ+η)*‖v‖ := by
    by_cases hx : X ∈ t
    · obtain ⟨C,hc,eq⟩ := map_cover h inA room cover (sub hx)
      exact ⟨C,fun _ => ⟨hc,eq⟩⟩
    exact ⟨0,fun e => (hx e).elim⟩
  choose f hf using ex
  by_contra! fail
  obtain ⟨X,hx,Y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := f) fail (fun _ hx => (hf _ hx).1)
  have a := (hf _ hx).2
  rw [eq] at a
  exact (sep _ hx _ hy ne).not_ge (shared_center pos a (hf _ hy).2)

end BGT.Gap.Power.Rotations
