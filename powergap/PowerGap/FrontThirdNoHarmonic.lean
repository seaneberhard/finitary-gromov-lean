/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirdAcrossChart

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Third

/-! The one-slot operator bounds apply directly to any moving family on two slots. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable {y : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem slot_acts {g : A₀ → E →L[ℝ] E} (dp : 0 < (finrank ℝ E:ℝ))
    (h : (finrank ℝ E:ℝ) * ‖slotCov univ g‖ ≤ 3) (w : E) :
    ∑ j, ‖g j w‖^2 ≤ (3/(finrank ℝ E:ℝ))*‖w‖^2 := by
  rw [← slot_sq,sq]
  rw [mul_comm] at h
  refine (real_inner_le_norm _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ dp).mpr h) (norm_nonneg _))) (norm_nonneg _)

theorem Selected.moving_slots (d : Selected t k (t^61687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (size : ∑ j, ‖y j‖^2 ≤ 1)
    (move : moves (relatives u B) (fun U => congrIsometry U U) y
      (pairScale t * rankTime t k η i)) :
    SliceFlat (clip Cᗮ ∘ y) (3/(finrank ℝ E:ℝ)) := by
  have dec : Decomposes (mat (raw y)) univ y := by
    intro v w
    rw [raw_at,sum_inner]
    simp only [real_inner_smul_left]
  obtain ⟨big,dim,hi⟩ := pair_room z.big
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b 34499700
  have room := (power_mono b (by decide : 34499700 ≤ (59812600:ℕ))).trans
    (show power t 59812600 ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have dp := p.trans_le room
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have fee := (pair_budget big ((Nat.cast_le.mpr z.dim).trans dim) hi p room time).1
  obtain ⟨l,r⟩ := d.pair_slots z le_rfl stop ext dec size (move.comm size) fee (subset_refl _)
  rw [← slot_lg univ (fun j => squash Cᗮ (y j))] at l
  rw [← slot_rg univ (fun j => squash Cᗮ (y j))] at r
  constructor
  · intro w
    simp only [Function.comp_apply,clip_apply,mat_vec]
    exact slot_acts dp l w
  intro w
  simp only [Function.comp_apply,clip_apply,mat_vec]
  exact slot_acts dp r w

end

/-! Masking both inputs amounts to retaining a subset of the already projected slices. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {z₀ : Finset D₀}

omit [Fintype Ω] in
theorem TwoIndex.pair (h : TwoIndex i j) : o = {j.val,i.val} := by
  ext l
  rw [mem_insert,mem_singleton]
  constructor
  · intro l₀
    rcases h.all ⟨l,l₀⟩ with e|e
    · exact Or.inr (congrArg Subtype.val e)
    · exact Or.inl (congrArg Subtype.val e)
  rintro (rfl|rfl)
  · exact j.prop
  exact i.prop

omit [Fintype Ω] [Fintype D₀] [FiniteDimensional ℝ E] in
theorem TwoIndex.gate (h : TwoIndex i j) (z₀ : Finset D₀) (v : (Ω → D₀) → E)
    (x : Ω → D₀) :
    screened z₀ o v x = Sketch.gate z₀ (x j) • screened z₀ {i.val} v x := by
  have a : j.val ∉ ({i.val} : Finset Ω) := by simp [h.diff]
  have e : walshMask z₀ o x = Sketch.gate z₀ (x j) * walshMask z₀ {i.val} x := by
    unfold walshMask
    exact (congrArg (fun l : Finset Ω => ∏ k ∈ l, Sketch.gate z₀ (x k)) h.pair).trans
      (prod_insert a)
  rw [screened,e,mul_smul]
  rfl

omit [Fintype Ω] [FiniteDimensional ℝ E] in
theorem TwoIndex.masked (h : TwoIndex i j) (z₀ : Finset D₀) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (g : {l // l ≠ i.val} → D₀) :
    h.source b₀ (screened z₀ o u) (h.tail D₀ g) =
      Sketch.gate z₀ (g ⟨j.val,h.diff⟩) •
        reframe (Sketch.splitAt i.val D₀) b₀ (screened z₀ {i.val} u) g := by
  have a (l : D₀) : (Sketch.splitAt i.val D₀).symm (l,g) j.val = g ⟨j.val,h.diff⟩ :=
    congrArg (fun e => e.2 ⟨j.val,h.diff⟩) ((Sketch.splitAt i.val D₀).apply_symm_apply (l,g))
  rw [h.single]
  simp only [reframe,pack,h.gate z₀ u,a,smul_sum,TensorProduct.smul_tmul,tmul_smul]

end

/-! The marginal operator bounds persist after compressing the other input. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {z₀ : Finset D₀}

theorem TwoIndex.project (h : TwoIndex i j) (al : Aligned b₀ z₀ C)
    (flat : SliceFlat (clip Cᗮ ∘ reframe (Sketch.splitAt i.val D₀) b₀ u) a) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ u))) a := by
  have sub (g : {l // l ≠ i.val} → D₀) :
      h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ u)) (h.tail D₀ g) =
        Sketch.gate z₀ (g ⟨j.val,h.diff⟩) •
          (clip Cᗮ ∘ reframe (Sketch.splitAt i.val D₀) b₀ u) g := by
    rw [h.masked,one_mask al]
  constructor
  · intro v
    rw [← (h.tail D₀).sum_comp]
    refine le_trans (sum_le_sum fun g _ => ?_) (flat.left v)
    rw [sub,Sketch.gate]
    split
    · rw [one_smul]
    simp
  intro v
  rw [← (h.tail D₀).sum_comp]
  refine le_trans (sum_le_sum fun g _ => ?_) (flat.right v)
  rw [sub,Sketch.gate]
  split
  · rw [one_smul]
  simp

end

/-! All three input estimates needed for the large covariance follow from the one-slot estimate. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem masked_energy (C : Submodule ℝ E) (o : Finset Ω) (z₀ : Finset D₀)
    (x : (Ω → D₀) → E) :
    ∑ l, ‖screened z₀ o (Cᗮ.starProjection ∘ x) l‖^2 ≤ ∑ l, ‖x l‖^2 := by
  refine sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [screened,norm_smul,Function.comp_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Cᗮ.norm_starProjection_apply_le _)
  rw [walshMask,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => by rw [gate];split <;> simp)

omit [Nonempty D₀] in
theorem Selected.projected_slices (d : Selected t k (t^61687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    {i₀ j₀ : ↥o} (h : TwoIndex i₀ j₀) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)))
      (3/(finrank ℝ E:ℝ)) := by
  have a := (reframe_total (Sketch.splitAt i₀.val D₀) b₀ x).le.trans en
  exact h.project al (d.moving_slots z stop ext a (move.pairs i₀.val))

theorem Selected.screened_bound (d : Selected t k (t^61687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (size : o.card = 2)
    (moving : Steady (relatives u B) b₀ (screened z₀ o (Cᗮ.starProjection ∘ x))
      (20 * tightTime t k η i)) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t 7300000 := by
  obtain ⟨i₀,j₀,h⟩ := choose_pair size
  have step₀ : k+1 ≤ t := by omega
  by_contra! high
  exact d.no_triple_flat z le_rfl stop h (d.projected_slices z step₀ ext al en move h)
    (h.across (d.projected_slices z step₀ ext al en move h.swap))
    (fun j => orthogonal_le ext.le (Cᗮ.smul_mem _ (proj_mem Cᗮ (x j))))
    ((masked_energy C o z₀ x).trans en) high moving

end

/-! Move a projection through the two tensor factors without any loss depending on dimension. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable [FiniteDimensional ℝ F]

theorem front_error (A : E →L[ℝ] E) (h : ‖A‖ ≤ 1) (V : Rot E) (U : Rot F)
    (X Y : E ⊗[ℝ] F) :
    ‖firstOp A X - congrIsometry V U (firstOp A Y)‖ ≤
      ‖X-congrIsometry V U Y‖ + commError A V * ‖Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (firstOp A (congrIsometry V U Y)) _).trans ?_
  rw [← first_sub,first_interchange]
  exact add_le_add ((first_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h))
    ((first_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map];rfl))

omit [FiniteDimensional ℝ E] in
theorem swap_action (V : Rot E) (v : E ⊗[ℝ] E) :
    commIsometry ℝ E E (congrIsometry V V v) =
      congrIsometry V V (commIsometry ℝ E E v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]

theorem clip_sides (Q : Submodule ℝ E) (v : E ⊗[ℝ] E) :
    clip Q v = firstOp Q.starProjection
      (commIsometry ℝ E E (firstOp Q.starProjection (commIsometry ℝ E E v))) := by
  apply mat_injective
  rw [clip_apply,mat_vec]
  ext x
  rw [first_apply,mat_swap,first_adjoint,mat_swap,adjoint_adjoint]
  rfl

theorem clip_error (Q : Submodule ℝ E) (V : Rot E) (v : E ⊗[ℝ] E) :
    ‖clip Q (congrIsometry V V v)-congrIsometry V V (clip Q v)‖ ≤
      2*commError Q.starProjection V * ‖v‖ := by
  rw [clip_sides,clip_sides]
  refine (front_error _ Q.starProjection_norm_le _ _ _ _).trans ?_
  rw [← swap_action,← map_sub,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,two_mul,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    ((first_contract _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)) (commError_nonneg _ _))
  rw [swap_action,first_interchange]
  exact (first_norm _ _).trans_eq (by
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    rfl)

end

/-! A one-slot screen costs twice the original commutator in operator norm on matrix space. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem clip_comm (Q : Submodule ℝ E) (V : Rot E) :
    commError (clip Qᗮ) (congrIsometry V V) ≤ 2*commError Q.starProjection V := by
  have e : commError Qᗮ.starProjection V = commError Q.starProjection V := by
    rw [commError,commError,show Qᗮ.starProjection = 1-Q.starProjection from
      Q.starProjection_orthogonal,sub_mul,one_mul,mul_sub,mul_one]
    rw [show (op V-Q.starProjection*op V)-(op V-op V*Q.starProjection) =
      -(Q.starProjection*op V-op V*Q.starProjection) by abel,norm_neg]
  refine opNorm_le_bound _ (mul_nonneg (by norm_num) (commError_nonneg _ _)) ?_
  intro x
  rw [← e]
  exact clip_error Qᗮ V x

theorem first_packed [FiniteDimensional ℝ F] {Y : Type} [Fintype Y]
    (c : OrthonormalBasis Y ℝ F) (A : E →L[ℝ] E) (x : Y → E) :
    pack c (A ∘ x) = firstOp A (pack c x) := by
  apply mat_injective
  ext y
  rw [first_apply,← c.sum_repr' y]
  simp only [map_sum,map_smul,pack_at,Function.comp_apply]

end

/-! One full reframe gives the motion of the screened tensor with the original number of inputs. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {z₀ : Finset D₀}

variable [FiniteDimensional ℝ F]

theorem motion_regroup (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (V : Rot E) (k : Ω) (c : OrthonormalBasis ({l // l ≠ k} → D₀) ℝ F) :
    motion b₀ u V = ‖slice (Sketch.splitAt k D₀) b₀ c u -
      congrIsometry (congrIsometry V V) (liftRot b₀ c V) (slice (Sketch.splitAt k D₀) b₀ c u)‖ := by
  unfold motion
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((displacement b₀ (rowBasis Ω D₀) u V).trans (slice_displacement k b₀ c u V).symm)

theorem motion_mask (al : Aligned b₀ z₀ C) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (V : Rot E) (k : Ω) (c : OrthonormalBasis ({l // l ≠ k} → D₀) ℝ F) :
    motion b₀ (screened z₀ {k} (Cᗮ.starProjection ∘ u)) V ≤
      motion b₀ u V + 2*commError C.starProjection V := by
  have p : ‖pack c (reframe (Sketch.splitAt k D₀) b₀ u)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,pack_norm,reframe_total]
    exact en
  rw [motion_regroup b₀ _ V k c,motion_regroup b₀ u V k c,slice,one_mask al,
    first_packed,slice]
  refine (front_error _ (clip_norm _) _ _ _ _).trans (add_le_add le_rfl ?_)
  exact (mul_le_of_le_one_right (commError_nonneg _ _) p).trans (clip_comm C V)

end

/-! Two successive one-input projections realize the screen on three slots. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem Steady.mask (mov : Steady D b₀ x δ) (en : ∑ l, ‖x l‖^2 ≤ 1)
    (al : Aligned b₀ z₀ C) (fix : Fixed D id C.starProjection ε) (k : Ω) :
    Steady D b₀ (screened z₀ {k} (Cᗮ.starProjection ∘ x)) (δ+4*ε) := by
  intro V hv
  have a := motion_mask al en V k (rowBasis {l // l ≠ k} D₀)
  have d : commError C.starProjection V ≤ ε := fix V hv
  linarith only [a,d,mov V hv]

omit [DecidableEq (Rot E)] [Nonempty D₀] [Fintype Ω] [Fintype D₀] in
theorem two_masks (C : Submodule ℝ E) (z₀ : Finset D₀) (x : (Ω → D₀) → E)
    (a b : Ω) (n : a ≠ b) :
    screened z₀ {a,b} (Cᗮ.starProjection ∘ x) =
      screened z₀ {a} (Cᗮ.starProjection ∘ screened z₀ {b} (Cᗮ.starProjection ∘ x)) := by
  funext f
  simp only [screened,walshMask,prod_insert (show a ∉ ({b} : Finset Ω) by simp [n]),
    prod_singleton,Function.comp_apply,map_smul,mul_smul,
    starProjection_eq_self_iff.mpr (proj_mem Cᗮ (x f))]

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem Steady.twice (mov : Steady D b₀ x δ) (en : ∑ l, ‖x l‖^2 ≤ 1)
    (al : Aligned b₀ z₀ C) (fix : Fixed D id C.starProjection ε)
    (size : o.card = 2) (le : δ ≤ ε) (p : 0 ≤ ε) :
    Steady D b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)) (20*ε) := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp size
  rw [two_masks C z₀ x a b n]
  exact ((mov.mask en al fix b).mask ((masked_energy _ _ _ _).trans en) al fix a).relax
    (by linarith only [le,p])

end

/-! No spread, supported, steady tensor of low order can be harmonic in every output-input pair. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable [Finite I]

theorem Selected.no_harmonic (d : Selected t k (t^61687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^59700000) (mat (raw x))) : False := by
  obtain ⟨o,size,high⟩ := d.steady_triple z stop ext al en support harm move ord spread
  obtain ⟨p₀,a₀,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have m := move.twice en al fix size (a₀.trans r₀) tp
  exact high.not_ge (d.screened_bound z stop ext al en move size m)

end

end Third
end Front
end BGT.Gap.Power.Rotations
