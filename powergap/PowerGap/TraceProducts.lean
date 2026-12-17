/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Polar

/-! Errors for approximation by rotations add along symmetric words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ε : ℝ}

theorem reverse_error {U : E ≃ₗᵢ[ℝ] E} {X Y : E →L[ℝ] E}
    (a : ‖op U - X‖ ≤ ε) (b : ‖Y‖ ≤ 1) (c : ‖X * Y - 1‖ ≤ ε) :
    ‖op (U⁻¹) - Y‖ ≤ 2*ε := by
  have e : op (U⁻¹) - Y = op (U⁻¹) * (1 - op U * Y) := by
    rw [mul_sub,mul_one,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [e]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans ?_)
  rw [norm_sub_rev,← sub_add_sub_cancel (op U * Y) (X * Y) 1]
  refine (norm_add_le _ _).trans ?_
  rw [← sub_mul,two_mul]
  exact add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) b).trans a)) c

theorem product_error {U : E ≃ₗᵢ[ℝ] E} {X Y Z : E →L[ℝ] E}
    {τ : ℝ} (a : ‖op U - X‖ ≤ ε) (b : ‖Z‖ ≤ 1) (c : ‖Y-Z‖ ≤ τ) :
    ‖op U * Y - X * Z‖ ≤ ε + τ := by
  rw [← sub_add_sub_cancel (op U * Y) (op U * Z) (X * Z)]
  refine (norm_add_le _ _).trans ?_
  rw [← mul_sub,← sub_mul,add_comm ε]
  exact add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (norm_op _)).trans c))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) b).trans a))

variable [DecidableEq (E ≃ₗᵢ[ℝ] E)] [DecidableEq (E →L[ℝ] E)]
  {A : Finset (E →L[ℝ] E)} {W : Finset (E ≃ₗᵢ[ℝ] E)}

/-- Powers of this alphabet include words of all shorter lengths. -/
def symmetric (W : Finset (E ≃ₗᵢ[ℝ] E)) : Finset (E ≃ₗᵢ[ℝ] E) :=
  insert 1 (W ∪ W⁻¹)

theorem trace_word (upper : ∀ X ∈ A, ‖X‖ ≤ 1)
    (close : ∀ U ∈ symmetric W, ∃ X ∈ A, ‖op U - X‖ ≤ ε)
    {p : ℕ} {V : E ≃ₗᵢ[ℝ] E} (mem : V ∈ (symmetric W)^p) :
    ∃ X ∈ A^p, ‖op V - X‖ ≤ p*ε := by
  induction p generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at mem
    rw [pow_zero]
    refine ⟨1,Finset.mem_one.mpr rfl,?_⟩
    simp [mem]
  | succ p ih =>
    rw [pow_succ] at mem ⊢
    obtain ⟨U,hu,T,ht,rfl⟩ := mem_mul.mp mem
    obtain ⟨X,hx,ex⟩ := ih hu
    obtain ⟨Y,hy,ey⟩ := close T ht
    refine ⟨X*Y,mem_mul.mpr ⟨X,hx,Y,hy,rfl⟩,?_⟩
    rw [map_mul,Nat.cast_succ,add_mul,one_mul]
    exact product_error ex (upper _ hy) ey

omit [DecidableEq (E →L[ℝ] E)] in
theorem trace_alphabet (pos : 0 ≤ ε) (one : 1 ∈ A)
    (upper : ∀ X ∈ A, ‖X‖ ≤ 1) (inv : ∀ X ∈ A, ∃ Y ∈ A, ‖X * Y - 1‖ ≤ ε)
    (close : ∀ U ∈ W, ∃ X ∈ A, ‖op U - X‖ ≤ ε) :
    ∀ U ∈ symmetric W, ∃ X ∈ A, ‖op U - X‖ ≤ 2*ε := by
  intro U hu
  rcases mem_insert.mp hu with rfl | hu
  · refine ⟨1,one,?_⟩
    rw [map_one,sub_self]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simp
    positivity
  rcases mem_union.mp hu with a | a
  · obtain ⟨X,hx,ex⟩ := close _ a
    exact ⟨X,hx,ex.trans (by linarith)⟩
  obtain ⟨V,hv,rfl⟩ := Finset.mem_inv.mp a
  obtain ⟨X,hx,ex⟩ := close V hv
  obtain ⟨Y,hy,ey⟩ := inv X hx
  refine ⟨Y,hy,?_⟩
  exact reverse_error ex (upper _ hy) ey

omit [DecidableEq (E ≃ₗᵢ[ℝ] E)] [DecidableEq (E →L[ℝ] E)] in
theorem retain_spacing {U V X Y : E →L[ℝ] E}
    (small : ε ≤ 1/4000) (a : 1/1000 < ‖X-Y‖)
    (b : ‖U-X‖ ≤ ε) (c : ‖V-Y‖ ≤ ε) : 1/2000 < ‖U-V‖ := by
  have p := norm_add_le (X-U) (U-Y)
  have q := norm_add_le (U-V) (V-Y)
  rw [sub_add_sub_cancel] at p q
  rw [norm_sub_rev U X] at b
  linarith only [a,b,c,p,q,small]

variable [FiniteDimensional ℝ E]

theorem rotate (pos : 0 ≤ ε) (small : ε ≤ 1/4000)
    (upper : ∀ X ∈ A, ‖X‖ ≤ 1)
    (lower : ∀ X ∈ A, ∀ v : E, (1-ε)*‖v‖ ≤ ‖X v‖)
    (sep : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → 1/1000 < ‖X-Y‖) :
    ∃ W : Finset (E ≃ₗᵢ[ℝ] E), W.card = A.card ∧
      (∀ U ∈ W, ∀ V ∈ W, U ≠ V → 1/2000 < ‖op U - op V‖) ∧
      ∀ U ∈ W, ∃ X ∈ A, ‖op U - X‖ ≤ ε := by
  classical
  have exist (X : E →L[ℝ] E) : ∃ U : E ≃ₗᵢ[ℝ] E, X ∈ A → ‖op U - X‖ ≤ ε := by
    by_cases h : X ∈ A
    · obtain ⟨U,hu⟩ := polar X pos (by linarith) (upper _ h) (lower _ h)
      exact ⟨U,fun _ => hu⟩
    exact ⟨1,fun e => (h e).elim⟩
  choose f hf using exist
  have near (X) (hx : X ∈ A) (Y) (hy : Y ∈ A) (ne : X ≠ Y) :
      1/2000 < ‖op (f X) - op (f Y)‖ :=
    retain_spacing small (sep _ hx _ hy ne) (hf _ hx) (hf _ hy)
  refine ⟨A.image f,card_image_of_injOn ?_,?_,?_⟩
  · intro X hx Y hy eq
    by_contra ne
    have a := near _ hx _ hy ne
    rw [eq,sub_self] at a
    apply a.not_ge
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simp
  · intro U hu V hv ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hv
    exact near X hx Y hy (fun e => ne (congrArg f e))
  intro U hu
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
  exact ⟨X,hx,hf X hx⟩

end BGT.Gap.Power.Rotations
