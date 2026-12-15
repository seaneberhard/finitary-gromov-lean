import Vtlean.NonVN.Reduction

/-!
# Disjoint translates from a separated image

Metric and combinatorial parts of the proof of the one-step reduction.
The function may take values in any pseudometric space.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S : Finset G} {T : Finset H} {k : ℕ} {x W a r ρ U : ℝ}

theorem exponent_ge (i : Fin k) : 1/8 ≤ exponent i := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  unfold exponent
  field_simp
  linarith

/-- The two radii in the disjoint-translate argument can each consume half
of the ambient radius. The letter length is w² and W means log w. -/
theorem inner_room (hW : 1 ≤ W) (i : Fin k) :
    exp (2*W) * scale (x - 1000*W) i ≤ scale x i / 2 := by
  unfold scale
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (exponent_ge i) (show 0 ≤ W by linarith)]

theorem cost_volume (f : H →* G) (hf : Function.Injective f) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hT : ∀ t ∈ T, f t ∈ ball S a) (h : a*r ≤ ρ) :
    volume T r ≤ volume S ρ :=
  Real.log_le_log (card_pos _ _) (Nat.cast_le.mpr
    ((card_transport f hf ha hr hT).trans (Finset.card_le_card (ball_mono h))))

theorem card_markImage_le (f : G →* H) (U : Finset G) : (markImage f U).card ≤ U.card := by
  classical
  exact Finset.card_image_le

theorem quotient_of_cover (N : Subgroup G) [N.Normal] {F : Finset G}
    (hcover : ∀ y ∈ ball S r, ∃ z ∈ F, z⁻¹*y ∈ N)
    (hF : (F.card : ℝ) ≤ exp U) :
    volume (markImage (QuotientGroup.mk' N) S) r ≤ U := by
  classical
  have h : ball (markImage (QuotientGroup.mk' N) S) r ⊆ markImage (QuotientGroup.mk' N) F := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (mem_map_ball _ _).mp hz
    obtain ⟨t,ht,he⟩ := hcover _ hy
    apply (mem_markImage _ _).mpr
    exact ⟨t,ht,QuotientGroup.eq.mpr he⟩
  apply (Real.log_le_iff_le_exp (card_pos _ _)).mpr
  exact le_trans (Nat.cast_le.mpr ((Finset.card_le_card h).trans (card_markImage_le _ _))) hF

variable {E : Type*} [PseudoMetricSpace E] {f : G → E} {ι : H →* G}

/-- Left multiplication by the successive letters stays in the allowed region.
Only a bound on individual letters there is required. -/
theorem word_motion (ha : 0 ≤ a) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hU : 0 ≤ U)
    (hT : ∀ t ∈ T, ι t ∈ ball S a) (hroom : a*r ≤ ρ/2)
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T)
    (hstep : ∀ t ∈ T, ∀ z ∈ ball S ρ, dist (f (ι t*z)) (f z) ≤ U)
    {y : H} (hy : y ∈ ball T r) {z : G} (hz : z ∈ ball S (ρ/2)) :
    dist (f (ι y*z)) (f z) ≤ r*U := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hr).mp hy
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hU)
  clear hy
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    rw [List.length_cons, Nat.cast_succ] at hl ⊢
    have ht : t ∈ T := hw.1.elim id (fun h => inv_inv t ▸ hsym _ h)
    have hlen : (w.length : ℝ) ≤ r := by linarith
    have hw' : w.prod ∈ ball T r := (mem_ball_iff hr).mpr ⟨w,hw.2,hlen,rfl⟩
    have hx : ι w.prod * z ∈ ball S ρ :=
      ball_mono (by linarith : a*r + ρ/2 ≤ ρ)
        (mem_ball_mul (mul_nonneg ha hr) (by positivity) (transport ι ha hr hT hw') hz)
    rw [List.prod_cons, map_mul, mul_assoc, add_mul, one_mul, add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add (hstep t ht _ hx) (ih hw.2 hlen))

/-- Distinct centers force distinct translates. This uses no regularity
of the map away from the specified ball. -/
theorem pack_products {X : Finset G} (hι : Function.Injective ι)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hU : 0 ≤ U)
    (hT : ∀ t ∈ T, ι t ∈ ball S a) (hroom : a*r ≤ ρ/2)
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T)
    (hstep : ∀ t ∈ T, ∀ z ∈ ball S ρ, dist (f (ι t*z)) (f z) ≤ U)
    (hX : X ⊆ ball S (ρ/2))
    (hsep : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' → 2*(r*U) < dist (f z) (f z')) :
    (ball T r).card * X.card ≤ (ball S ρ).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => ι p.1 * p.2)
  · rintro ⟨t,z⟩ hp
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp hp
    exact ball_mono (by linarith : a*r + ρ/2 ≤ ρ)
      (mem_ball_mul (mul_nonneg ha hr) (by positivity) (transport ι ha hr hT ht) (hX hz))
  · rintro ⟨t,z⟩ hp ⟨t',z'⟩ hp' he
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp hp
    obtain ⟨ht',hz'⟩ := Finset.mem_product.mp hp'
    change ι t * z = ι t' * z' at he
    have hez : z = z' := by
      by_contra hne
      have hx := word_motion ha hr hρ hU hT hroom hsym hstep ht (hX hz)
      have hy := word_motion ha hr hρ hU hT hroom hsym hstep ht' (hX hz')
      change dist (f (ι t*z)) (f z) ≤ r*U at hx
      rw [he,dist_comm] at hx
      exact (hsep z hz z' hz' hne).not_ge
        ((dist_triangle _ _ _).trans ((add_le_add hx hy).trans (by linarith)))
    subst z'
    exact Prod.ext (hι (mul_right_cancel he)) rfl

theorem saving_of_products {X : Finset G} {M : ℝ}
    (hX : exp M ≤ (X.card : ℝ))
    (h : (ball T r).card * X.card ≤ (ball S ρ).card) :
    M ≤ volume S ρ - volume T r := by
  have hx : 0 < (X.card : ℝ) := (Real.exp_pos _).trans_le hX
  have hp : ((ball T r).card : ℝ) * (X.card : ℝ) ≤ (ball S ρ).card := by exact_mod_cast h
  have hv := Real.log_le_log (mul_pos (card_pos _ _) hx) hp
  rw [Real.log_mul (card_pos _ _).ne' hx.ne'] at hv
  unfold volume
  linarith [(Real.le_log_iff_exp_le hx).mpr hX]

/-- Restrict the marking to its underlying subgroup without altering its letters. -/
def internal (K : Subgroup G) (A : Finset G) : Finset K :=
  A.preimage K.subtype K.subtype_injective.injOn

@[simp] theorem mem_internal {K : Subgroup G} {A : Finset G} {t : K} :
    t ∈ internal K A ↔ (t : G) ∈ A := Finset.mem_preimage

theorem internal_generates {K : Subgroup G} {A : Finset G}
    (hA : Subgroup.closure (A : Set G) = K) :
    Subgroup.closure (internal K A : Set K) = ⊤ := by
  apply Subgroup.map_injective K.subtype_injective
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.subtype_range]
  have he : K.subtype '' (internal K A : Set K) = (A : Set G) := by
    ext g
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_internal.mp ht
    · intro hg
      have hk : g ∈ K := hA ▸ Subgroup.subset_closure hg
      exact ⟨⟨g,hk⟩,mem_internal.mpr hg,rfl⟩
  rwa [he]

/-- Assemble the local saving from a quotient cover, short marked layers
and a per-letter displacement bound. No analytic regularity of f is assumed. -/
theorem reduction_of_motion {P A X F : Finset G} {j : Fin k} {D : ℕ} {C c : ℝ}
    (N : Subgroup G) [N.Normal]
    (hW : 1 ≤ W) (hP : (P : Set G) ⊆ N)
    (hcover : ∀ y ∈ ball S (exp W), ∃ z ∈ F, z⁻¹*y ∈ P)
    (hF : (F.card : ℝ) ≤ exp (C * (D : ℝ)^2))
    (hlayers : ∀ a < depth x, ∃ B : Finset G, Subgroup.closure (B : Set G) = derived N a ∧
      B ⊆ ball S (exp (2*W)))
    (hA : Subgroup.closure (A : Set G) = derived N (depth x))
    (hsym : ∀ t ∈ A, t⁻¹ ∈ A)
    (hletters : A ⊆ ball S (exp (2*W)))
    (hU : 0 ≤ U)
    (hstep : ∀ t ∈ A, ∀ z ∈ ball S (scale x j), dist (f (t*z)) (f z) ≤ U)
    (hX : X ⊆ ball S (scale x j / 2)) (hcard : exp (c*D*x/k) ≤ (X.card : ℝ))
    (hsep : ∀ z ∈ X, ∀ z' ∈ X, z ≠ z' →
      2*(scale (x-1000*W) j * U) < dist (f z) (f z')) :
    Nonempty (ReductionData S x C c j D W) := by
  let K := derived N (depth x)
  let B := internal K A
  have hb : ∀ t ∈ B, K.subtype t ∈ ball S (exp (2*W)) :=
    fun _ ht => hletters (mem_internal.mp ht)
  have hsymm : ∀ t ∈ B, t⁻¹ ∈ B := fun t ht =>
    mem_internal.mpr (hsym t (mem_internal.mp ht))
  refine ⟨⟨N,inferInstance,?_,hlayers,B,internal_generates hA,hb,?_,?_,?_⟩⟩
  · apply quotient_of_cover N _ hF
    intro y hy
    obtain ⟨z,hz,h⟩ := hcover y hy
    exact ⟨z,hz,hP h⟩
  · apply cost_volume K.subtype K.subtype_injective (exp_pos _).le (exp_pos _).le hb
    rw [← exp_add,exp_le_exp]
    linarith
  · intro i
    exact cost_volume K.subtype K.subtype_injective (exp_pos _).le (exp_pos _).le hb
      ((inner_room hW i).trans (half_le_self (exp_pos _).le))
  · exact saving_of_products hcard (pack_products K.subtype_injective
      (exp_pos _).le (exp_pos _).le (exp_pos _).le hU hb (inner_room hW j) hsymm
      (fun t ht => hstep t (mem_internal.mp ht)) hX hsep)

end Vtlean.NonVN
