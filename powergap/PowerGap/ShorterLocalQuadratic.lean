/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianEntropy
public import PowerGap.PilotPrelude
public import PowerGap.ShorterCoreMidpoint
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterSignAverage
public import PowerGap.WeightedWords

/-! Finding an almost invariant average while preserving arbitrary midpoint-closed tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_blend_bound (u : ‖A‖ ≤ a) (v : ‖B‖ ≤ a) : ‖blend A B‖ ≤ a := by
  rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le A B,u,v]

variable [Nontrivial E]

theorem probe_blend (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (P : (E →L[ℝ] E) → Prop) (closed : ∀ A B, P A → P B → P (blend A B))
    (short : ∀ k ≤ m, ∀ V ∈ C^k, P (op V)) :
    ∃ A : E →L[ℝ] E, P A ∧ ∀ V ∈ C, ‖op V*A-A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, P (op V*A) := by
    induction k with
    | zero =>
      refine ⟨1, by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A g
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      rw [show op W * blend (op V*A) A = blend (op (W*V)*A) (op W*A) by
        rw [blend,blend,map_mul,mul_smul_comm,mul_add,mul_assoc]]
      exact closed _ _ (q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v))
        (q j (by omega) W w)
  obtain ⟨A,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Controlling the action of the starting average on any nearly fixed operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem probe_word_move (fixed : ∀ V ∈ C, ‖op V*B-B‖ ≤ ε) (U : Rot E) (h : U ∈ C^l) :
    ‖op U*B-B‖ ≤ l*ε := by
  induction l generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    rw [h,map_one,one_mul,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ l ih =>
    rw [pow_succ'] at h
    obtain ⟨V,v,W,w,rfl⟩ := mem_mul.mp h
    rw [map_mul,mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (op V*B) _).trans
      (add_le_add (by rw [← mul_sub,op_left]; exact ih W w) (fixed V v))

variable [Nontrivial E]

theorem probe_seed (C : Finset (Rot E)) (pos : 0 ≤ δ)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ (∀ V ∈ C, ‖op V*A-A‖ ≤ δ) ∧
      ∀ (B : E →L[ℝ] E) (ε : ℝ), 0 ≤ ε → (∀ V ∈ C, ‖op V*B-B‖ ≤ ε) →
        ‖A*B-B‖ ≤ m*ε := by
  let P := fun A : E →L[ℝ] E => ‖A‖ ≤ 1 ∧ ∀ (B : E →L[ℝ] E) (ε : ℝ),
    0 ≤ ε → (∀ V ∈ C, ‖op V*B-B‖ ≤ ε) → ‖A*B-B‖ ≤ m*ε
  have closed : ∀ A B, P A → P B → P (blend A B) := by
    rintro A B ⟨a,p⟩ ⟨b,q⟩
    refine ⟨probe_blend_bound a b,?_⟩
    intro W x xp fixed
    rw [show blend A B * W-W = blend (A*W-W) (B*W-W) by
      rw [blend,blend,smul_mul_assoc,add_mul]; module]
    exact probe_blend_bound (p W x xp fixed) (q W x xp fixed)
  have short : ∀ k ≤ m, ∀ V ∈ C^k, P (op V) := by
    intro k le V v
    refine ⟨norm_op _,?_⟩
    intro B x xp fixed
    exact (probe_word_move fixed V v).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) xp)
  obtain ⟨A,⟨p,u⟩,v⟩ := probe_blend pos many P closed short
  exact ⟨A,p,v,u⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A word making the squared norm of the remaining test contract by a fixed factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

variable [Nontrivial E]

omit [DecidableEq (Rot E)] [Nontrivial E] in
theorem probe_inner_close (F A B : E →L[ℝ] E)
    (x : a < ⟪vec F,vec (F*A)⟫) (y : a < ⟪vec F,vec (F*B)⟫) :
    a < ⟪vec F,vec (F*blend A B)⟫ := by
  rw [blend,mul_smul_comm,mul_add,vec_smul,vec_add]
  erw [real_inner_smul_right (vec F) _ ((1:ℝ)/2),inner_add_right]
  linarith only [x,y]

omit [DecidableEq (Rot E)] [Nontrivial E] in
theorem probe_inner_bound (F B : E →L[ℝ] E) (h : ‖F*B‖ ≤ a) :
    ⟪vec F,vec (F*B)⟫ ≤ (‖vec F‖^2+finrank ℝ E*a^2)/2 := by
  have v := (vec_bound (F*B)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))
  have b := sq_nonneg ‖vec F-vec (F*B)‖
  rw [norm_sub_sq_real] at b
  linarith only [b,v]

theorem probe_save (F : E →L[ℝ] E) (C : Finset (Rot E)) (pos : 0 ≤ δ)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (kill : ∀ B : E →L[ℝ] E, (∀ V ∈ C, ‖op V*B-B‖ ≤ δ) → ‖F*B‖ ≤ a) :
    ∃ k ≤ m, ∃ V ∈ C^k, 4*‖vec (blend F (F*op V))‖^2 ≤ 3*‖vec F‖^2+finrank ℝ E*a^2 := by
  by_contra! bad
  let P := fun B : E →L[ℝ] E =>
    (‖vec F‖^2+finrank ℝ E*a^2)/2 < ⟪vec F,vec (F*B)⟫
  have small : ∀ k ≤ m, ∀ V ∈ C^k, P (op V) := by
    intro k le V v
    have h := bad k le V v
    unfold P
    have eq : ‖vec (F*op V)‖^2 = ‖vec F‖^2 := by rw [vec_scale,vec_scale,frame_right]
    rw [blend,vec_smul,vec_add,norm_smul,Real.norm_of_nonneg (by norm_num),
      mul_pow,norm_add_sq_real,eq] at h
    linarith only [h]
  obtain ⟨B,p,b⟩ := probe_blend pos many P (probe_inner_close F) small
  exact p.not_ge (probe_inner_bound F B (kill B b))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! An additional word increases the approximation error by at most the error of the word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_step (p : ‖F‖ ≤ 2) (h : ‖op V*B-B‖ ≤ ε) :
    ‖blend F (F*op V)*B-F*B‖ ≤ ε := by
  have e : blend F (F*op V)*B-F*B = ((1:ℝ)/2) • (F * (op V*B-B)) := by
    rw [blend,smul_mul_assoc,add_mul,mul_assoc,mul_sub]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [(norm_mul_le F (op V*B-B)).trans
    (mul_le_mul p h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))]

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_apply (p : ‖F‖ ≤ 2) (h : ‖op V x-x‖ ≤ ε) :
    ‖blend F (F*op V) x-F x‖ ≤ ε := by
  have e : blend F (F*op V) x-F x = ((1:ℝ)/2) • F (op V x-x) := by
    rw [blend,smul_apply,add_apply,mul_apply_eq_comp,map_sub]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [(F.le_opNorm (op V x-x)).trans
    (mul_le_mul p h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))]

theorem probe_energy {b d r z v : ℝ} (dl : 0 ≤ d) (tl : 0 ≤ b)
    (p : v ≤ r+d*b^2) (q : 4*z ≤ 3*v+d*b^2) (δ : ℝ) (ep : 0 ≤ δ) :
    z ≤ 3/4*r+d*(b+δ)^2 := by
  linarith only [p,q,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ tl (le_add_of_nonneg_right ep) 2) dl]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Repeated contractions giving a short list of model words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

variable [Nontrivial E]

theorem probe_list (one : 1 ∈ C) (pos : 0 ≤ δ) (mp : 1 ≤ m)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 2)
    (init : ∀ B : E →L[ℝ] E, (∀ V ∈ C, ‖op V*B-B‖ ≤ δ) → ‖A*B‖ ≤ a)
    (ap : 0 ≤ a) (j : ℕ) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∃ F : E →L[ℝ] E,
      ‖F‖ ≤ 2 ∧ ‖vec F‖^2 ≤ (3/4:ℝ)^j*‖vec A‖^2 + (finrank ℝ E)*(a+j*δ)^2 ∧
      (∀ B : E →L[ℝ] E, (∀ V ∈ C^(m^j), ‖op V*B-B‖ ≤ δ) → ‖F*B‖ ≤ a+j*δ) ∧
      ∀ (x : E) (ε : ℝ), 0 ≤ ε → (∀ V ∈ s, ‖op V x-x‖ ≤ ε) → ‖F x-A x‖ ≤ j*ε := by
  induction j with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,A,bound,?_,?_,?_⟩
    · simp only [pow_zero,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · simpa only [pow_zero,pow_one,Nat.cast_zero,zero_mul,add_zero] using init
    · intro x ε ep f
      simp
  | succ j ih =>
    obtain ⟨s,sub,card,F,p,z,h,k⟩ := ih
    obtain ⟨l,le,V,v,y⟩ := probe_save F _ pos many h
    have inc : C^(m^j) ⊆ C^(m^(j+1)) :=
      pow_subset_pow_right one (Nat.pow_le_pow_right mp (by omega))
    have vv : V ∈ C^(m^(j+1)) := by
      rw [pow_succ,pow_mul]
      exact pow_subset_pow_right (one_mem_pow one) le v
    refine ⟨insert V s,insert_subset vv (sub.trans inc),
      (card_insert_le _ _).trans (by omega),blend F (F*op V),?_,?_,?_,?_⟩
    · exact probe_blend_bound p (by rw [op_right]; exact p)
    · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ' (3/4:ℝ) j,mul_assoc (3/4:ℝ)]
      exact probe_energy (by positivity) (by positivity) z y _ pos
    · intro B f
      have u := probe_step p (f V vv)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_comm _ δ]
      exact (norm_le_norm_sub_add _ (F*B)).trans
        (add_le_add u (h B fun W w => f W (inc w)))
    · intro x ε ep f
      have u := probe_apply p (f V (mem_insert_self _ _))
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F x) _).trans
        (add_le_add u (k x ε ep fun W w => f W (mem_insert_of_mem w)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Simultaneous tests for all vectors with an explicit length bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_fixed (e : ‖op V*A-A‖ ≤ δ) (z : ‖F‖ ≤ a)
    (f : ‖F x-(1-A : E →L[ℝ] E) x‖ ≤ ε) :
    ‖op V x-x‖ ≤ (2*a+δ)*‖x‖+2*ε := by
  have c := (F.le_opNorm x).trans (mul_le_mul_of_nonneg_right z (norm_nonneg _))
  have g : ‖x-A x‖ ≤ ε+a*‖x‖ := by
    rw [norm_sub_rev] at f
    exact (norm_le_norm_sub_add ((1-A : E →L[ℝ] E) x) (F x)).trans (add_le_add f c)
  have r := ((op V*A-A).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  rw [sub_apply,mul_apply_eq_comp] at r
  have u : ‖op V x-op V (A x)‖ ≤ ε+a*‖x‖ := by
    rw [← map_sub,op_apply,LinearIsometryEquiv.norm_map]
    exact g
  have h := norm_sub_le_norm_sub_add_norm_sub (op V x) (op V (A x)) x
  have w := norm_sub_le_norm_sub_add_norm_sub (op V (A x)) (A x) x
  rw [norm_sub_rev (A x)] at w
  linarith only [u,g,r,h,w]

variable [Nontrivial E]

theorem probe_detect {μ : ℝ} (one : 1 ∈ C) (pos : 0 ≤ δ) (mp : 1 ≤ m)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (pp : 0 ≤ μ) (more : 4*(finrank ℝ E : ℝ) < l*μ^2)
    (ap : 0 ≤ a) (en : (3/4:ℝ)^j*((finrank ℝ E:ℝ)*2^2) +
       (finrank ℝ E)*(l*δ+j*δ)^2 ≤ a^2) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∀ (x : E) (ε : ℝ), 0 ≤ ε →
      (∀ V ∈ s, ‖op V x-x‖ ≤ ε) → ∀ V ∈ C, ‖op V x-x‖ ≤ (2*a+μ)*‖x‖ + 2*(j*ε) := by
  obtain ⟨A,p,q,g⟩ := probe_seed C pp more
  have z : ‖(1-A : E →L[ℝ] E)‖ ≤ 2 := by
    have b := norm_sub_le (1 : E →L[ℝ] E) A
    rw [norm_one] at b
    linarith only [p,b]
  have init (B : E →L[ℝ] E) (h : ∀ V ∈ C, ‖op V*B-B‖ ≤ δ) :
      ‖(1-A)*B‖ ≤ l*δ := by
    rw [sub_mul,one_mul,norm_sub_rev]
    exact g B _ pos h
  obtain ⟨s,sub,card,F,_,v,_,fit⟩ := probe_list one pos mp many z init (by positivity) j
  have b := (vec_bound (1-A)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) z 2) (by positivity))
  have f := (norm_lt_vec F).trans (le_of_sq_le_sq (v.trans (le_trans
    (add_le_add_left (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (3/4:ℝ)^j)) _) en)) ap)
  exact ⟨s,sub,card,fun x ε ep h V u => probe_fixed (q V u) f (fit x ε ep h)⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Applying the finite probe lemma to a group action, retaining words in the original alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Nontrivial H]

omit [FiniteDimensional ℝ E] in
theorem probe_action {μ : ℝ} (rep : Rot E →* Rot H) (one : 1 ∈ C)
    (pos : 0 ≤ δ) (mp : 1 ≤ m) (many : 4*(finrank ℝ H : ℝ) < m*δ^2)
    (pp : 0 ≤ μ) (more : 4*(finrank ℝ H : ℝ) < l*μ^2)
    (ap : 0 ≤ a) (en : (3/4:ℝ)^j*((finrank ℝ H:ℝ)*2^2) +
       (finrank ℝ H)*(l*δ+j*δ)^2 ≤ a^2) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∀ (x : H) (ε : ℝ), 0 ≤ ε →
      (∀ V ∈ s, ‖rep V x-x‖ ≤ ε) → ∀ V ∈ C, ‖rep V x-x‖ ≤ (2*a+μ)*‖x‖ + 2*(j*ε) := by
  have unit : (1 : Rot H) ∈ C.image rep := mem_image.mpr ⟨1,one,map_one rep⟩
  obtain ⟨S,sub,c,f⟩ := probe_detect unit pos mp many pp more ap en
  rw [← image_pow] at sub
  have r (Z : Rot H) : ∃ V : Rot E, Z ∈ S → V ∈ C^(m^j) ∧ rep V = Z := by
    by_cases h : Z ∈ S
    · obtain ⟨V,w,v⟩ := mem_image.mp (sub h)
      exact ⟨V,fun _ => ⟨w,v⟩⟩
    exact ⟨1,fun z => (h z).elim⟩
  choose g q using r
  refine ⟨S.image g,?_,card_image_le.trans c,?_⟩
  · intro V w
    obtain ⟨Y,z,rfl⟩ := mem_image.mp w
    exact (q Y z).1
  intro x ε ep obs V v
  refine f x ε ep ?_ (rep V) (mem_image_of_mem _ v)
  intro Y y
  have u := obs (g Y) (mem_image_of_mem _ y)
  rw [(q Y y).2] at u
  exact u

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_comm_eq (U V : Rot E) :
    ‖act V (op U)-op U‖ = ‖op V*op U-op U*op V‖ := by
  rw [← op_right V (act V (op U)-op U),sub_mul,act,mul_assoc _ (op V⁻¹),
    ← map_mul op V⁻¹ V,inv_mul_cancel,map_one,mul_one]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A short list of words testing commutation with every letter in operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open TensorProduct
variable [Nontrivial E]

theorem probe_conjugacy {μ : ℝ} (one : 1 ∈ C)
    (pos : 0 ≤ δ) (mp : 1 ≤ m) (many : 4*(finrank ℝ E : ℝ)^2 < m*δ^2)
    (pp : 0 ≤ μ) (more : 4*(finrank ℝ E : ℝ)^2 < l*μ^2)
    (ap : 0 ≤ a) (en : (3/4:ℝ)^j*((finrank ℝ E:ℝ)^2*2^2) +
       (finrank ℝ E:ℝ)^2*(l*δ+j*δ)^2 ≤ a^2) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∀ (U : Rot E) (ε : ℝ), 0 ≤ ε →
      (∀ V ∈ s, ‖op V*op U-op U*op V‖ ≤ ε) →
      ∀ V ∈ C, ‖op V*op U-op U*op V‖ ≤ (2*a+μ+2*j*ε)*√(finrank ℝ E:ℝ) := by
  have d : (finrank ℝ (E ⊗[ℝ] E) : ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [finrank_tensorProduct,Nat.cast_mul,sq]
  have pd : 0 < finrank ℝ (E ⊗[ℝ] E) := by
    rw [finrank_tensorProduct]
    exact Nat.mul_pos finrank_pos finrank_pos
  let := finrank_pos_iff.mp pd
  rw [← d] at many more en
  obtain ⟨s,sub,card,p⟩ := probe_action adRot one pos mp many pp more ap en
  refine ⟨s,sub,card,?_⟩
  intro U ε ep h V v
  have near (W : Rot E) (w : W ∈ s) :
      ‖adRot W (vec (op U))-vec (op U)‖ ≤ √(finrank ℝ E:ℝ)*ε := by
    rw [ad_vec,← vec_sub]
    exact vec_small ((probe_comm_eq U W).trans_le (h W w))
  have e := p (vec (op U)) _ (by positivity) near V v
  rw [ad_vec,← vec_sub] at e
  have b := vec_small (norm_op U)
  rw [mul_one] at b
  rw [← probe_comm_eq]
  refine ((norm_lt_vec _).trans e).trans ?_
  exact (add_le_add_left (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ 2*a+μ)) _).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Operator error for unitary words over the real numbers. Both translations are isometries. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


def ud (U V : Rot E) := ‖op U-op V‖
def ce (U V : Rot E) := ud (U*V) (V*U)

theorem ud.symm (U V : Rot E) : ud U V = ud V U := norm_sub_rev _ _
theorem ud.nonneg (U V : Rot E) : 0 ≤ ud U V := norm_nonneg _
theorem ud.tri (U V W : Rot E) : ud U W ≤ ud U V + ud V W :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem ud.left (U V W : Rot E) : ud (U*V) (U*W) = ud V W := by
  simp only [ud,map_mul,← mul_sub,op_left]
theorem ud.right (U V W : Rot E) : ud (V*U) (W*U) = ud V W := by
  simp only [ud,map_mul,← sub_mul,op_right]
theorem ud.inv (U V : Rot E) : ud U⁻¹ V⁻¹ = ud U V := by
  rw [← ud.left V,← ud.right U]
  rw [mul_assoc,inv_mul_cancel,mul_one,mul_inv_cancel,one_mul,ud.symm V U]

theorem ce.op_eq (U V : Rot E) : ce U V = commError (op U) V := by
  simp only [ce,ud,map_mul,commError]

theorem ce.symm (U V : Rot E) : ce U V = ce V U := ud.symm _ _
theorem ce.nonneg (U V : Rot E) : 0 ≤ ce U V := ud.nonneg _ _
theorem ce.comm (U V : Rot E) : ud ⁅U,V⁆ 1 = ce U V := by
  rw [← ud.right (V*U),one_mul,show ⁅U,V⁆*(V*U) = U*V by rw [commutatorElement_def]; group]
  rfl

theorem ce.inv (U V : Rot E) : ce U⁻¹ V = ce U V := by
  rw [ce,← ud.left U,← ud.right U,ce]
  simp only [mul_inv_cancel_left,mul_assoc,inv_mul_cancel,mul_one,ud.symm (V*U) (U*V)]
theorem ce.inv_right (U V : Rot E) : ce U V⁻¹ = ce U V := by
  rw [ce.symm,ce.inv,ce.symm]

theorem ce.mul (U V W : Rot E) : ce (U*V) W ≤ ce U W + ce V W := by
  unfold ce
  refine (ud.tri _ (U*W*V) _).trans ?_
  rw [mul_assoc U V W,mul_assoc U W V,ud.left,← mul_assoc U W V,← mul_assoc W U V,
    ud.right,add_comm]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Choosing a large cell successively for several observations, without losing more than the product of the costs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

def Tight (s : Finset I) (R : I → Rot E) (ρ : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ud (R i) (R j) ≤ ρ

def Shrink (s b : Finset I) (N : ℕ) : Prop :=
  b ⊆ s ∧ b.Nonempty ∧ s.card ≤ N*b.card

theorem Shrink.trans {f : Finset I} (h : Shrink s b N) (u : Shrink b f M) :
    Shrink s f (N*M) := by
  refine ⟨u.1.trans h.1,u.2.1,h.2.2.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ u.2.2

theorem Tight.sub (p : Tight s R ρ) (h : b ⊆ s) : Tight b R ρ :=
  fun i hi j hj => p i (h hi) j (h hj)

theorem shrink_cost [Finite I] (h : s.Nonempty) (p : 0 ≤ ρ)
    (u : cost s (fun i => op (R i)) ρ ≤ N) :
    ∃ b, Shrink s b N ∧ Tight b R ρ := by
  obtain ⟨f,small,eq⟩ := realization s (fun i => op (R i)) ρ
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (small.trans u))
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  intro x hx y hy
  exact close_in_cell p eq _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem shrink_many (h : s.Nonempty) {J : Type} [DecidableEq J] {t : Finset J}
    (Y : J → I → Rot E)
    (cut : ∀ j ∈ t, ∀ v ⊆ s, v.Nonempty → ∃ b, Shrink v b N ∧ Tight b (Y j) ρ) :
    ∃ b, Shrink s b (N^t.card) ∧ ∀ j ∈ t, Tight b (Y j) ρ := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨s,⟨Subset.rfl,h,by simp⟩,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨b,small,u⟩ := ih (fun k hk => cut k (mem_insert_of_mem hk))
    obtain ⟨a,sh,w⟩ := cut j (mem_insert_self _ _) b small.1 small.2.1
    rw [card_insert_of_notMem hj,pow_succ]
    refine ⟨a,small.trans sh,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|m
    · exact w
    exact (u k m).sub sh.1

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A maximal operator packing and a largest cell for any finite collection of records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


variable {I J : Type} {s : Finset I} {c : Finset J}

def UDSeparated (D : Finset (Rot E)) (δ : ℝ) :=
  ∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ud U V

def UDMesh (D K : Finset (Rot E)) (δ : ℝ) :=
  ∀ U ∈ D, ∃ V ∈ K, ud U V ≤ δ

theorem ud.net (D : Finset (Rot E)) (pos : 0 ≤ δ) :
    ∃ K ⊆ D, UDSeparated K δ ∧ UDMesh D K δ :=
  net_exists D (fun U => op U) pos

theorem large_record (ne : s.Nonempty) {p : I → J → Prop}
    (test : ∀ i ∈ s, ∃ z ∈ c, p i z) :
    ∃ b, Shrink s b c.card ∧ ∃ z ∈ c, ∀ i ∈ b, p i z := by
  have : Nonempty J := by obtain ⟨i,h⟩ := ne; obtain ⟨z,_⟩ := test _ h; exact ⟨z⟩
  choose! f into ok using test
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (ne.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,f i,into _ hi,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (card_le_card (image_subset_iff.mpr into)))
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact ok _ (mem_filter.mp hx).1

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A fine operator packing gives a coarse packing as soon as each coarse cell has few fine records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

def FineCells (C : Finset (Rot E)) (ε δ : ℝ) (N : ℕ) :=
  ∀ A ⊆ C, UDSeparated A ε → ∀ X ∈ A, (∀ Y ∈ A, ud Y X ≤ δ+δ) → A.card ≤ N

omit [DecidableEq (Rot E)] in
theorem FineCells.bridge (pay : FineCells C ε δ N) (pos : 0 ≤ δ)
    (ne : S.Nonempty) (sub : S ⊆ C) (sep : UDSeparated S ε) :
    ∃ A ⊆ S, UDSeparated A δ ∧ S.card ≤ A.card*N := by
  obtain ⟨A,a,g,h⟩ := ud.net S pos
  refine ⟨A,a,g,?_⟩
  obtain ⟨T,w,X,_,v⟩ := large_record ne (p := fun i j => ud i j ≤ δ) h
  refine w.2.2.trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨Y,y⟩ := w.2.1
  apply pay _ (w.1.trans sub) (fun _ u _ d e => sep _ (w.1 u) _ (w.1 d) e) _ y
  intro Z z
  exact (ud.tri _ X _).trans (add_le_add (v _ z) ((ud.symm _ _).trans_le (v _ y)))

omit [DecidableEq (Rot E)] in
theorem FineCells.raise (pay : FineCells C ε δ (2^N)) (pos : 0 ≤ δ)
    (inside : S ⊆ C) (sep : UDSeparated S ε)
    (big : 4 ≤ m) (base : N ≤ l) (many : 2^(m*l) < S.card) :
    ∃ A ⊆ S, UDSeparated A δ ∧ 2^(m/2*l) ≤ A.card := by
  obtain ⟨A,a,g,h⟩ := pay.bridge pos (card_pos.mp ((by positivity : 0 < 2^(m*l)).trans many))
    inside sep
  refine ⟨A,a,g,Nat.le_of_mul_le_mul_right (le_trans ?_ (many.le.trans h)) (by positivity)⟩
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_le_mul_right l (by omega : m/2+1 ≤ m)
  rw [Nat.add_mul,one_mul] at t
  omega

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Restrict products to a family of invariant spaces. Values away from the subgroup are irrelevant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}

structure Actions (H : Subgroup (Rot E)) (P : ∀ i, Rot E → Rot (F' i)) : Prop where
  unit (i : J) : P i 1 = 1
  mul (i : J) {U V : Rot E} (u : U ∈ H) (v : V ∈ H) : P i (U*V) = P i U * P i V

theorem Actions.inv (act : Actions H P) (i : J) (u : U ∈ H) : P i U⁻¹ = (P i U)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← act.mul i (H.inv_mem u) u,inv_mul_cancel,act.unit]

theorem Actions.bracket (act : Actions H P) (i : J) (u : U ∈ H) (v : V ∈ H) :
    P i ⁅U,V⁆ = ⁅P i U,P i V⁆ := by
  rw [commutatorElement_def,commutatorElement_def,
    act.mul i (H.mul_mem (H.mul_mem u v) (H.inv_mem u)) (H.inv_mem v),
    act.mul i (H.mul_mem u v) (H.inv_mem u),act.mul i u v,act.inv i u,act.inv i v]

theorem Actions.conj (act : Actions H P) (i : J) (u : U ∈ H) (v : V ∈ H) :
    P i (U*V*U⁻¹) = P i U*P i V*(P i U)⁻¹ := by
  rw [act.mul i (H.mul_mem u v) (H.inv_mem u),act.mul i u v,act.inv i u]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The commutator contracts quadratically in the two displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ud.unit_mul (U V : Rot E) : ud (U*V) 1 ≤ ud U 1 + ud V 1 := by
  refine (ud.tri _ V _).trans ?_
  exact add_le_add (by simpa only [one_mul] using (ud.right V U 1).le) le_rfl

theorem ud.unit_rel (U V : Rot E) : ud (U⁻¹*V) 1 = ud U V := by
  rw [← ud.left U (U⁻¹*V) 1,mul_inv_cancel_left,mul_one,ud.symm]

theorem ud.unit_conj (U V : Rot E) : ud (U*V*U⁻¹) 1 = ud V 1 := by
  rw [← ud.right U,mul_assoc,inv_mul_cancel,mul_one,one_mul]
  simpa only [mul_one] using ud.left U V 1

theorem ud.quad (U V : Rot E) : ud ⁅U,V⁆ 1 ≤ 2*ud U 1*ud V 1 := by
  rw [ce.comm,ce,ud,ud,ud,map_mul,map_mul,map_one,
    show op U * op V - op V * op U =
      (op U - 1)*(op V - 1) - (op V - 1)*(op U - 1) by noncomm_ring]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
