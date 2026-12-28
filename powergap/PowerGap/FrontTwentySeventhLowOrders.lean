/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSampleError

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A single table controls the compressed variance and the padded energy. -/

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

variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]

def signLoss (a : ℝ) (z : Finset D₀) (y : (Ω → D₀) → E) : ℝ :=
  ∑ s ∈ (univ : Finset Ω).powerset.erase ∅, (2/a)^s.card *
    purity (splitSet s D₀) (screened z s y)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] [Nonempty D₀] in
theorem sign_list {a : ℝ} {y : (Ω → D₀) → E} (tag : GoodTag z₀ f)
    (en : ∑ i, ‖x i‖^2 ≤ 1) (p : 0 < a)
    (fee : 4*Fintype.card Ω ≤ Fintype.card M₀)
    (low : signLoss (Fintype.card M₀) z₀ y ≤ a/2) :
    ∃ u : Ω → Table M₀ D₀,
      ‖sampled (taggedRows f u) y - raw y‖^2 ≤ a ∧
      padEnergy (taggedRows f u) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool)) := by
  have size : 4*Fintype.card Ω ≤ Fintype.card (M₀ × (WalshBits D₀ → Bool)) := by
    rw [Fintype.card_prod]
    exact fee.trans (Nat.le_mul_of_pos_right _ (Fintype.card_pos))
  have fit : (Fintype.card Ω:ℝ)*(2 / Fintype.card (M₀ × (WalshBits D₀ → Bool))) ≤ 1/2 := by
    have e : (↑(4*Fintype.card Ω:ℕ):ℝ) ≤ Fintype.card (M₀ × (WalshBits D₀ → Bool)) :=
      Nat.cast_le.mpr size
    push_cast at e
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [e]
  have w := (screened_variance M₀ tag y).trans low
  have b := walsh_pad_bound M₀ tag en fit
  obtain ⟨u,r,s⟩ := joint_budget _ _ (half_pos p) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg (taggedRows f u) x) w b
  exact ⟨u,r.trans_eq (mul_div_cancel₀ _ (by norm_num)),s.trans_eq (by ring)⟩

end

/-! The first marginal has the original mass. Set the joint variance target. -/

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

variable {Ω : Type} [Fintype Ω]

theorem raw_total (v : Ω → E) {D : Type} [Fintype D] (f : OrthonormalBasis D ℝ E) :
    ∑ i, ⟪mat (raw v) (f i),f i⟫ = ∑ j, ‖v j‖^2 := by
  simp only [raw_energy]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e := (norm_quad f (v j) 1).symm
  simp only [one_mul] at e
  exact (sum_congr rfl fun i _ => congrArg (fun z : ℝ => z^2)
    (real_inner_comm (f i) (v j))).trans e

theorem raw_cov {v : Ω → E} (en : ∑ j, ‖v j‖^2 ≤ 1) : Covariance (mat (raw v)) := by
  refine ⟨raw_symm _,fun x => ?_,fun f => (raw_total v f).le.trans en⟩
  rw [raw_energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem variance_budget (big : 120000000 ≤ t) (dp : 0 < a) (loss : a*b ≤ (power t 517)⁻¹) :
    b ≤ (a*power t 516)⁻¹/2 := by
  have h : 6000001 ≤ t := by omega
  have cp := power_pos h 516
  have m : 2*power t 516 ≤ power t 517 := by
    rw [power,power,pow_succ' t 516,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ t)) (by positivity)
  have u := loss.trans (inv_anti₀ (by positivity) m)
  rw [← one_div,le_div_iff₀ (by positivity)] at u
  rw [le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  linarith only [u]

end

/-! A necessary variance cost for every admissible tensor, charging one vector per probe. -/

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

theorem FieldData.sign_criterion (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^97592800))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^12992000)
    (np : 0 < n) (sz : n ≤ t^27187000) (fee : Fintype.card Ω*n ≤ t^27187000)
    (pad : 4*Fintype.card Ω ≤ n)
    (rk : finrank ℝ P ≤ t^70405000)
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^70405000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (power t 517)⁻¹ < (finrank ℝ E:ℝ)*signLoss n z₀ (Pᗮ.starProjection ∘ x) := by
  by_contra! h
  have g := z.big
  have tp : 6000001 ≤ t := by omega
  have dp : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  have : NeZero n := ⟨np.ne'⟩
  obtain ⟨f,tag⟩ := some_tag z₀
  have m := variance_budget z.big dp h
  have r := inv_pos.mpr (mul_pos dp (power_pos tp 516))
  obtain ⟨u₀,a,e⟩ := sign_list (M₀:=Fin n) (y:=Pᗮ.starProjection ∘ x) tag en r
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  obtain ⟨O,sym,sm,eq⟩ := sample_error P (taggedRows f u₀) x dp tp a
  have v := z.visible keep (by omega : k+1 ≤ t) (raw_cov en) spread first rk sym sm eq
  obtain ⟨q,T,C,d⟩ := z.turning keep stop
  have rank : 2*finrank ℝ P ≤ finrank ℝ E := by
    have := z.room.2.2.1
    omega
  exact d.no_sample z.big z.dim z.large (z.later (by omega : k ≤ t)).2.2.1 ord
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) rank fix b₀ tag al.right test e v

end

/-! Flatness bounds the trace on any small collection of basis vectors. -/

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

variable {Ω : Type} [Fintype Ω] {x y : Ω → E}
  {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {u : Finset (Fin (finrank ℝ E))}

theorem trace_little (f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (u : Finset (Fin (finrank ℝ E))) (x : Ω → E) :
    ∑ i ∈ u, ⟪mat (raw x) (f i),f i⟫ ≤ (u.card:ℝ)*‖mat (raw x)‖ := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have r := (real_inner_le_norm (mat (raw x) (f i)) (f i)).trans
    (mul_le_mul_of_nonneg_right ((mat (raw x)).le_opNorm (f i)) (norm_nonneg _))
  simpa only [f.orthonormal.norm_eq_one,mul_one] using r

theorem flat_spread (mass : 1/2 ≤ ∑ i, ‖x i‖^2)
    (flat : (r:ℝ)*‖mat (raw x)‖ ≤ 1/4) : Spread r (mat (raw x)) := by
  intro f u h
  have a := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans flat)
  have b := raw_total x f
  rw [← sum_add_sum_compl u] at b
  linarith only [a,b,mass]

theorem trace_shift (f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (u : Finset (Fin (finrank ℝ E))) (x y : Ω → E) :
    ∑ i ∈ u, ⟪mat (raw x) (f i),f i⟫ ≤
      2*(∑ i ∈ u, ⟪mat (raw y) (f i),f i⟫)+2*∑ j, ‖x j-y j‖^2 := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    ⟪mat (raw (fun j => x j-y j)) (f i),f i⟫) (subset_univ u)
      (fun i _ _ => by rw [raw_energy]; exact sum_nonneg fun _ _ => sq_nonneg _)
  rw [raw_total] at a
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [raw_energy,raw_energy,raw_energy,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [inner_sub_left]
  nlinarith only [sq_nonneg (⟪x j,f i⟫ - 2*⟪y j,f i⟫)]

end

/-! Only the original tensor needs a flat marginal. The correction is paid in Hilbert norm. -/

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

variable {Ω : Type} [Fintype Ω] {x y : Ω → E}
  {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {u : Finset (Fin (finrank ℝ E))}

theorem nearby_spread (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (r:ℝ)*‖mat (raw x)‖ ≤ 1/8)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread r (mat (raw y)) := by
  intro f u h
  have a := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans flat)
  have b := raw_total x f
  rw [← sum_add_sum_compl u] at b
  linarith only [a,b,mass,err,trace_shift f uᶜ x y]

theorem flat_room {d : ℕ} (big : 120000000 ≤ t) (high : t^70479000 < d)
    (p : 0 ≤ a) (flat : (d:ℝ)*a ≤ 100) : (↑(t^70405000:ℕ):ℝ)*a ≤ 1/8 := by
  have h : 800*t^70405000 ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 800 ≤ t)).trans ((pow_succ' t _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans high.le))
  have l : (800:ℝ)*(↑(t^70405000:ℕ):ℝ) ≤ d := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right l p,flat]

theorem shift_flat (big : 120000000 ≤ t) (high : t^70479000 < finrank ℝ E)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (finrank ℝ E:ℝ)*‖mat (raw x)‖ ≤ 100)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread (t^70405000) (mat (raw y)) :=
  nearby_spread mass (flat_room big high (norm_nonneg _) flat) err

end

/-! Separate the first two levels of the variance and sum the geometric remainder. -/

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

def levelCost (a b z : ℝ) (k : ℕ) :=
  if k = 0 then 0 else if k = 1 then a*b else if k = 2 then a^2*z else a^k

theorem level_nonneg (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ μ) (k : ℕ) :
    0 ≤ levelCost a b μ k := by
  unfold levelCost
  split_ifs <;> positivity

theorem level_series (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ μ) (s : (n:ℝ)*a ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • levelCost a b μ k ≤
      (n:ℝ)*a*b+((n:ℝ)*a)^2*μ+2*((n:ℝ)*a)^3 := by
  have e (k : ℕ) (_ : k ∈ range n) :
      n.choose (k+1+1+1) • levelCost a b μ (k+1+1+1) ≤
        ((n:ℝ)*a)^3*((n:ℝ)*a)^k := by
    rw [nsmul_eq_mul,show levelCost a b μ (k+1+1+1) = a^(k+1+1+1) by
      unfold levelCost; rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)],
      ← pow_add,show 3+k = k+1+1+1 by omega,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
  have w := sum_le_sum e
  rw [← mul_sum] at w
  have l := w.trans (mul_le_mul_of_nonneg_left (partial_bound _ (by positivity) s)
    (by positivity))
  have c : n.choose 2 • levelCost a b μ 2 ≤ ((n:ℝ)*a)^2*μ := by
    rw [nsmul_eq_mul,show levelCost a b μ 2 = a^2*μ by simp [levelCost],mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (sq_nonneg _)) r
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n+1 ≤ n+1+1+1))
    (fun k _ _ => by rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (level_nonneg p q r k))).trans ?_
  rw [sum_range_succ',sum_range_succ',sum_range_succ',
    show levelCost a b μ 0 = 0 by simp [levelCost],smul_zero,add_zero,
    show levelCost a b μ (0+1) = a*b by simp [levelCost],
    show n.choose (0+1) = n by simp]
  simp only [nsmul_eq_mul,Nat.reduceAdd] at l c ⊢
  linarith only [l,c]

end

/-! The variance on a compressed tensor only needs pair and triple estimates. -/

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

variable [DecidableEq D₀] [DecidableEq Ω] {z₀ : Finset D₀} {α β a : ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] [DecidableEq Ω] [Fintype Ω] [Fintype D₀] in
theorem screen_norm (z₀ : Finset D₀) (s : Finset Ω) (x : (Ω → D₀) → E) (i : Ω → D₀) :
    ‖screened z₀ s x i‖ ≤ ‖x i‖ := by
  rw [screened,norm_smul,walshMask,norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro j _
  unfold gate
  split <;> simp

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem sign_sum (en : ∑ i, ‖x i‖^2 ≤ 1)
    (ap : 0 ≤ a) (lo : 0 ≤ α) (hi : 0 ≤ β) (fit : (Fintype.card Ω:ℝ)*(2/a) ≤ 1/2)
    (pair : ∀ s : Finset Ω, s.card = 1 → purity (splitSet s D₀) (screened z₀ s x) ≤ α)
    (triple : ∀ s : Finset Ω, s.card = 2 → purity (splitSet s D₀) (screened z₀ s x) ≤ β) :
    signLoss a z₀ x ≤
        (Fintype.card Ω:ℝ)*(2/a)*α + ((Fintype.card Ω:ℝ)*(2/a))^2*β +
         2*((Fintype.card Ω:ℝ)*(2/a))^3 := by
  let f := levelCost (2/a) α β
  have b (s : Finset Ω) (h : s ∈ univ.powerset.erase ∅) :
      (2/a)^s.card * purity (splitSet s D₀) (screened z₀ s x) ≤ f s.card := by
    have u : s.card ≠ 0 := fun hu => (mem_erase.mp h).1 (card_eq_zero.mp hu)
    unfold f levelCost
    rw [ite_eq_right u]
    split
    next e => rw [e,pow_one]; exact mul_le_mul_of_nonneg_left (pair s e) (by positivity)
    split
    next e => rw [e]; exact mul_le_mul_of_nonneg_left (triple s e) (by positivity)
    refine mul_le_of_le_one_right (by positivity) ((purity_le _ _).trans ?_)
    have w := (sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (screen_norm z₀ s x i) 2)).trans en
    exact pow_le_one₀ (sum_nonneg fun i _ => sq_nonneg _) w
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,levelCost],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact level_series (by positivity) lo hi fit

end

/-! Range for the probe count, and the three contributions to variance at low order. -/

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

variable {d : ℕ}

theorem few_probes (big : 120000000 ≤ t) (ord : j ≤ t^100000) :
    4*j ≤ t^27080000 ∧ j*t^27080000 ≤ t^27187000 ∧
    (j:ℝ)*(2/power t 27080000) ≤ invPower t 26960000 := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  · rw [div_eq_mul_inv,← mul_assoc,mul_comm (j:ℝ)]
    have o : (j:ℝ) ≤ power t 100000 := Nat.cast_le.mpr ord
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ) ≤ 2))
      (invPower_pos (by omega) 27080000).le).trans
      (power_inv_gain (by omega) (by decide) (by norm_num))

theorem few_budget (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (pos : 0 ≤ a) (sm : a ≤ invPower t 26960000) :
    (d:ℝ)*(a*invPower t 44354699+a^2*invPower t 17390000+2*a^3) ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have e : (d:ℝ) ≤ power t 71300000 := Nat.cast_le.mpr dim
  have u : (d:ℝ)*(a*invPower t 44354699) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right sm (invPower_pos h _).le)
      (mul_nonneg pos (invPower_pos h _).le) (power_pos h _).le).trans ?_
    rw [invPower_mul]
    exact power_inv_bound h (by decide)
  have v : (d:ℝ)*(a^2*invPower t 17390000) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos sm 2)
      (invPower_pos h _).le) (mul_nonneg (sq_nonneg _) (invPower_pos h _).le)
      (power_pos h _).le).trans ?_
    rw [invPower_pow,invPower_mul]
    exact power_inv_bound h (by decide)
  have w : (d:ℝ)*a^3 ≤ invPower t 518 := by
    refine (mul_le_mul e (pow_le_pow_left₀ pos sm 3) (by positivity)
      (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by decide)
  linarith only [u,v,w,invPower_gain h (by decide : 517 < 518) (by norm_num : (4:ℝ) ≤ 6000001)]

end

/-! Low-order variance must be visible on a pair or on a triple. -/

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

theorem FieldData.low_orders (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^97592800))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^100000)
    (rk : finrank ℝ P ≤ t^70405000)
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^70405000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (∃ o : Finset Ω, o.card = 1 ∧ invPower t 44354699 <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) ∨
    (∃ o : Finset Ω, o.card = 2 ∧ invPower t 17390000 <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) := by
  by_contra! h
  have g := z.big
  have tp : 6000001 ≤ t := by omega
  have hp : 0 < t := by omega
  obtain ⟨pad,fee,e⟩ := few_probes z.big ord
  have hi := z.sign_criterion keep stop (ord.trans (Nat.pow_le_pow_right hp (by decide)))
    (pow_pos hp _) (Nat.pow_le_pow_right hp (by decide)) fee pad rk fix al en spread first test
  have fit := e.trans ((invPower_tiny tp (by decide : 1 ≤ 26960000)).trans
    (by norm_num : (1:ℝ)/6000001 ≤ 1/2))
  have py := power_pos tp 27080000
  have en' : ∑ i, ‖(Pᗮ.starProjection ∘ x) i‖^2 ≤ 1 :=
    (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Pᗮ.norm_starProjection_apply_le (x i)) 2).trans en
  have u := sign_sum en' py.le (invPower_pos tp 44354699).le (invPower_pos tp 17390000).le
    fit h.1 h.2
  exact hi.not_ge ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
    (few_budget g z.dim (by positivity) e))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
