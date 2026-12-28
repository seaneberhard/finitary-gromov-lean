/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFifthRanks

/-! FrontThirtyFifthLowOrders -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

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
    (keep : Shrink s u (2^(t^101462800))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^13343000)
    (np : 0 < n) (sz : n ≤ t^27187000) (fee : Fintype.card Ω*n ≤ t^27187000)
    (pad : 4*Fintype.card Ω ≤ n)
    (rk : finrank ℝ P ≤ t^74275000)
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^74275000) (mat (raw x)))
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

theorem flat_room {d : ℕ} (big : 120000000 ≤ t) (high : t^74349000 < d)
    (p : 0 ≤ a) (flat : (d:ℝ)*a ≤ 100) : (↑(t^74275000:ℕ):ℝ)*a ≤ 1/8 := by
  have h : 800*t^74275000 ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 800 ≤ t)).trans ((pow_succ' t _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans high.le))
  have l : (800:ℝ)*(↑(t^74275000:ℕ):ℝ) ≤ d := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right l p,flat]

theorem shift_flat (big : 120000000 ≤ t) (high : t^74349000 < finrank ℝ E)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (finrank ℝ E:ℝ)*‖mat (raw x)‖ ≤ 100)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread (t^74275000) (mat (raw y)) :=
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

theorem few_budget (big : 120000000 ≤ t) (dim : d ≤ t^74650000)
    (pos : 0 ≤ a) (sm : a ≤ invPower t 26960000) :
    (d:ℝ)*(a*invPower t 47704699+a^2*invPower t 20740000+2*a^3) ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have e : (d:ℝ) ≤ power t 74650000 := Nat.cast_le.mpr dim
  have u : (d:ℝ)*(a*invPower t 47704699) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right sm (invPower_pos h _).le)
      (mul_nonneg pos (invPower_pos h _).le) (power_pos h _).le).trans ?_
    rw [invPower_mul]
    exact power_inv_bound h (by decide)
  have v : (d:ℝ)*(a^2*invPower t 20740000) ≤ invPower t 518 := by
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
    (keep : Shrink s u (2^(t^101462800))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^100000)
    (rk : finrank ℝ P ≤ t^74275000)
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^74275000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (∃ o : Finset Ω, o.card = 1 ∧ invPower t 47704699 <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) ∨
    (∃ o : Finset Ω, o.card = 2 ∧ invPower t 20740000 <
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
  have u := sign_sum en' py.le (invPower_pos tp 47704699).le (invPower_pos tp 20740000).le
    fit h.1 h.2
  exact hi.not_ge ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
    (few_budget g z.dim (by positivity) e))

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthWideRank -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Transport of covariance, harmonicity and row support from a tensor to its marginal. -/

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

variable {Ω : Type} [Fintype Ω] {y : Ω → E ⊗[ℝ] E} {J K : E →L[ℝ] E}

theorem raw_transport [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (x : Ω → E) :
    mat (raw (A ∘ x)) = (A.comp (mat (raw x))).comp (adjoint A) := by
  ext z
  change mat (raw (A ∘ x)) z = A (mat (raw x) (adjoint A z))
  simp only [raw_at,Function.comp_apply,map_sum,map_smul,adjoint_inner_right]

theorem raw_clip (Q : Submodule ℝ E) (y : Ω → E ⊗[ℝ] E) :
    raw (clip Q ∘ y) = vec (clip Q * mat (raw y) * clip Q) := by
  conv_lhs => rw [← vec_mat (raw _)]
  rw [raw_transport,clip_adjoint]
  rfl

theorem raw_harmonic (h : ∀ i, PairHarmonic J K (y i)) (z : E ⊗[ℝ] E) :
    PairHarmonic J K (mat (raw y) z) := by
  intro a b c d
  rw [raw_at,inner_sum]
  exact sum_eq_zero fun i _ => by rw [real_inner_smul_right,h i a b c d,mul_zero]

theorem raw_rows (h : ∀ i, Pᗮ.starProjection * mat (y i) = mat (y i)) (z : E ⊗[ℝ] E) :
    Pᗮ.starProjection * mat (mat (raw y) z) = mat (mat (raw y) z) := by
  simp only [raw_at,map_sum,map_smul,mul_sum,mul_smul_comm,h]

end

/-! The Walsh mask on one input and the output is precisely the two-slot projection. -/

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

open CutGram
variable {Ω D₀ : Type} [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀]
    {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ : Finset D₀}
    {J K : E →L[ℝ] E}

omit [DecidableEq D₀] [Fintype Ω] in
theorem reframe_rows_off (support : ∀ i, x i ∈ Pᗮ) (b₀ : OrthonormalBasis D₀ ℝ E)
    (a : Ω) (y : {i // i ≠ a} → D₀) :
    Pᗮ.starProjection * mat (reframe (Sketch.splitAt a D₀) b₀ x y) =
      mat (reframe (Sketch.splitAt a D₀) b₀ x y) := by
  ext z
  change Pᗮ.starProjection (mat (reframe (Sketch.splitAt a D₀) b₀ x y) z) = _
  rw [← b₀.sum_repr' z]
  simp only [map_sum,map_smul,reframe,pack_at,starProjection_eq_self_iff.mpr (support _)]

omit [Fintype Ω] in
theorem one_mask (al : Aligned b₀ z₀ C) (x : (Ω → D₀) → E) (a : Ω) :
    reframe (Sketch.splitAt a D₀) b₀ (screened z₀ {a} (Cᗮ.starProjection ∘ x)) =
      clip Cᗮ ∘ reframe (Sketch.splitAt a D₀) b₀ x := by
  funext y
  rw [Function.comp_apply,← rebuild b₀ (clip _ _)]
  unfold reframe
  apply congrArg (pack b₀)
  funext i
  have l : (Sketch.splitAt a D₀).symm (i,y) a = i :=
    congrArg Prod.fst ((Sketch.splitAt a D₀).apply_symm_apply (i,y))
  rw [clip_apply,mat_vec]
  change _ = Cᗮ.starProjection (mat (pack b₀ _) (Cᗮ.starProjection (b₀ i)))
  rw [al i,map_smul,pack_at,map_smul,screened,walshMask,prod_singleton,l]
  rfl

theorem one_purity (al : Aligned b₀ z₀ C) (x : (Ω → D₀) → E) (a : Ω) :
    purity (splitSet {a} D₀) (screened z₀ {a} (Cᗮ.starProjection ∘ x)) =
      ‖vec (clip Cᗮ * mat (raw (reframe (Sketch.splitAt a D₀) b₀ x)) * clip Cᗮ)‖^2 := by
  rw [block_purity (split_cooperates {a}),← block_purity (single_cooperates a),
    purity_eq _ b₀,one_mask al,raw_clip]

end

/-! Each one-input term in the sign variance is small on the same enlarged subspace. -/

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

variable [Finite I]

omit [Nonempty D₀] in
theorem Selected.one_variance (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (o : Finset Ω) (h : o.card = 1) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t 47704699 := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp h
  have n := (reframe_total (Sketch.splitAt a D₀) b₀ x).le.trans en
  rw [one_purity al]
  exact d.pair_purity z stop ext (raw_cov n) ((move a).comm n)
    (raw_harmonic (harm a)) (raw_rows (reframe_rows_off support b₀ a))

end

/-! A tensor meeting the sign and harmonicity conditions has a large three-slot marginal. -/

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

variable [Finite I]

theorem Selected.force_triple (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^74275000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η (k+1)))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η (k+1))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t 20740000 <
      purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) := by
  have hi := (rank_range (k:=k) z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2
  have fix : Fixed (relatives u B) id C.starProjection (clockAt t η (k+1)) :=
    fun _ h => (ext.fixed _ h).trans hi
  refine (z.low_orders (d.keep z.room.1 le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    ext.rank fix al en spread first test).resolve_left ?_
  rintro ⟨o,h,lt⟩
  exact lt.not_ge (d.one_variance z (by omega) ext al en support harm move o h)

end

/-! Keep the actual tolerance of the enlarged projection for a second, weaker spectral test. -/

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

def tightTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  9*(rankStep t ^ 30*(rankStep t * rankTime t k η i))

theorem WindowAt.reduce (d : WindowAt s B J K r b N θ i u P) (hi : δ ≤ θ (i+1)) :
    WindowAt s B J K r b N (fun j => if j = i+1 then δ else θ j) i u P := by
  refine ⟨d.step,d.sub,d.rank,d.field,?_,?_⟩
  · simp only [show i ≠ i+1 by omega, ite_false]
    exact d.fixed
  intro v sub C rk fld fix
  simp only [ite_true] at fix
  exact d.next v sub C rk fld (fun _ h => (fix _ h).trans hi)

theorem Selected.tight (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      Fixed (relatives u B) id C.starProjection (tightTime t k η i) ∧
      finrank ℝ C ≤ finrank ℝ P + t^47705000 := by
  obtain ⟨tp,ep,room,dim⟩ := z.room
  obtain ⟨a,l,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have big := (rank_width z.big).1
  have x : ((2^(t^100000):ℕ):ℝ) = rankStep t := by
    rw [rankStep,tower,Nat.cast_pow,Nat.cast_ofNat]
  have w := d.reduce (show tightTime t k η i ≤ rankTime t k η (i+1) from h)
  have y := w.capture d.same z.units z.left z.right (z.rigid _ (d.keep tp cap d.same)) room
    (m:=2^(t^100000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans l) (by simpa using l) (by rw [x,ite_eq_left rfl]; exact le_rfl)
    (by rw [ite_eq_left rfl]; exact h.trans r)
  rw [x,ite_eq_left rfl] at y
  obtain ⟨C,c⟩ := y
  refine ⟨C,⟨c.le,c.rank,c.added,c.field,fun _ g => (c.fixed _ g).trans h,c.cap⟩,c.fixed,?_⟩
  exact (finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left (extra_count tp c.added) _)

end

/-! The remaining precision allows a second capture with a smaller accuracy parameter. -/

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

def wideTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  testScale t ^ 100 * tightTime t k η i

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem wide_budget (big : 120000000 ≤ t) (h : 0 ≤ rankTime t k η i) :
    rankStep t * rankTime t k η i ≤ tightTime t k η i ∧
    tightTime t k η i ≤ wideTime t k η i ∧
    wideTime t k η i ≤ 9*(testScale t ^ 30 * wideTime t k η i) ∧
    9*(testScale t ^ 30 * wideTime t k η i) ≤ rankTime t k η (i+1) := by
  have m := (rank_width big).1
  have b : 6000001 ≤ t := by omega
  have a : 80000 ≤ testScale t := tower_big b _ (by decide)
  have mp : 1 ≤ rankStep t := by linarith
  have ap : 1 ≤ testScale t := by linarith
  have p : 0 ≤ tightTime t k η i := by unfold tightTime; positivity
  have q : 0 ≤ wideTime t k η i := by unfold wideTime; positivity
  refine ⟨?_,le_mul_of_one_le_left p (one_le_pow₀ ap),?_,?_⟩
  · unfold tightTime
    linarith only [show 0 ≤ rankStep t * rankTime t k η i by positivity,
      le_mul_of_one_le_left (show 0 ≤ rankStep t * rankTime t k η i by positivity)
        (one_le_pow₀ mp (n:=30))]
  · linarith only [q,le_mul_of_one_le_left q (one_le_pow₀ ap (n:=30))]
  have f : 81 * testScale t ^ 130 ≤ rankStep t :=
    (mul_le_mul_of_nonneg_right (by linarith : 81 ≤ testScale t) (by positivity)).trans
      ((pow_succ' _ _).symm.le.trans (tower_raise b (by decide) (by omega)))
  have eq : rankTime t k η (i+1) = rankStep t ^ 32 * rankTime t k η i := by
    unfold rankTime
    rw [pow_succ _ i]
    ring
  rw [eq,wideTime,tightTime]
  linarith only [mul_le_mul_of_nonneg_right f
    (show 0 ≤ rankStep t ^ 31 * rankTime t k η i by positivity)]

end

/-! A bound on the extra rank for tests made after applying all three projections. -/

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

theorem Selected.wide_small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (wideTime t k η i)) :
    finrank ℝ T ≤ t^47705000 := by
  obtain ⟨tp,ep,room,_⟩ := z.room
  obtain ⟨a,l,_,r⟩ := rank_adjacent z.big ep.le d.step stop
  obtain ⟨big,dim,_⟩ := z.test_room
  obtain ⟨h,j,o,e⟩ := wide_budget z.big a
  have x : ((2^(t^1000):ℕ):ℝ) = testScale t := by
    rw [testScale,tower,Nat.cast_pow,Nat.cast_ofNat]
  have low := l.trans (h.trans j)
  have hard := z.rigid _ (d.keep tp cap sub)
  obtain ⟨C,c⟩ := d.capture sub z.units z.left z.right hard room
    (m:=2^(t^1000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans low) low (by rw [x]; exact e) r
  rw [x] at c
  have rank := small_fixed hard (o.trans (e.trans r)) half fix
  have num := inv_small big (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at num
  exact extra_count tp (c.residual_rank (by positivity) (by linarith only [num]) orth rank fix)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthForbidCuts -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Bound the trace on an arbitrary coordinate plane by the large eigenvalues and the cutoff. -/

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

variable {L : Type} [Fintype L] {f : OrthonormalBasis L ℝ E} {w : L → ℝ}
    {u : Finset L} {θ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem band_quad (d : Diagonal f W w) (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (x : E) :
    ⟪W x,x⟫ ≤ θ*‖x‖^2 + ∑ i ∈ u, w i * ⟪f i,x⟫^2 := by
  classical
  rw [eval_quad d,norm_quad f,← sum_add_sum_compl u,← sum_add_sum_compl u
    (fun i => θ * ⟪f i,x⟫^2)]
  have h := sum_le_sum (s:=uᶜ) fun i hi => mul_le_mul_of_nonneg_right
    (lo i (mem_compl.mp hi)) (sq_nonneg ⟪f i,x⟫)
  linarith only [h,sum_nonneg (s:=u) (fun i _ => mul_nonneg p (sq_nonneg ⟪f i,x⟫))]

omit [FiniteDimensional ℝ E] in
theorem trace_band (d : Diagonal f W w) (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (nn : ∀ i, 0 ≤ w i) (g : OrthonormalBasis L ℝ E) (v : Finset L) :
    ∑ j ∈ v, ⟪W (g j),g j⟫ ≤ v.card*θ + ∑ i ∈ u, w i := by
  classical
  refine (sum_le_sum (s:=v) (fun j _ => band_quad d p lo (g j))).trans ?_
  simp only [g.orthonormal.norm_eq_one,one_pow,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right (nn i) ?_
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun j => ⟪f i,g j⟫^2)
    (subset_univ v) (fun _ _ _ => sq_nonneg _)
  rw [g.sum_sq_inner_left,f.orthonormal.norm_eq_one,one_pow] at h
  exact h

end

/-! A spectral band carrying positive covariance eigenvalues remains in the supported subspace. -/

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

variable {L : Type} [Fintype L] {f : OrthonormalBasis L ℝ E} {w : L → ℝ}
    {u : Finset L} {θ : ℝ} {Ω : Type} [Fintype Ω] {x : Ω → E}

theorem band_rank (d : Diagonal f (mat (raw x)) w)
    (sub : ∀ j, x j ∈ Pᗮ) (pos : 0 < θ) (hi : ∀ i ∈ u, θ < w i) :
    axis f u ≤ Pᗮ := by
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have h : mat (raw x) (f i) ∈ Pᗮ := by
    rw [raw_at]
    exact Pᗮ.sum_mem fun j _ => Pᗮ.smul_mem _ (sub j)
  rw [d.eval] at h
  have a := Pᗮ.smul_mem (w i)⁻¹ h
  rwa [inv_smul_smul₀ (pos.trans (hi _ i.prop)).ne'] at a

theorem band_spread {L₀ : ℕ}
    {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {w : Fin (finrank ℝ E) → ℝ}
    {u : Finset (Fin (finrank ℝ E))}
    (d : Diagonal f (mat (raw x)) w) (nn : ∀ i, 0 ≤ w i)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2)
    (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (limit : (r:ℝ)*θ ≤ 1/8) (few : u.card ≤ L₀)
    (flat : (L₀:ℝ)*‖mat (raw x)‖ ≤ 1/8) :
    Spread r (mat (raw x)) := by
  intro g v h
  have a := trace_band d p lo nn g v
  have e := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (norm_nonneg _)).trans flat)
  simp only [diag_entry d] at e
  have k := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) p).trans limit
  have t := raw_total x g
  rw [← sum_add_sum_compl v] at t
  linarith only [t,mass,a,e,k]

end

/-! Precision needed for a weakly flat tensor on the three previously projected slots. -/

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

def passTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  testScale t ^ 60 * tightTime t k η i

theorem pass_budget {i : ℕ} (big : 80000 ≤ testScale t)
    (dim : a ≤ testScale t) (p : 0 ≤ a) (q : 0 ≤ tightTime t k η i) :
    a^2 * (((testScale t ^ 4)⁻¹)⁻¹ * passTime t k η i) ≤ wideTime t k η i := by
  have h : 1 ≤ testScale t := by linarith
  rw [inv_inv,passTime,wideTime]
  calc
    _ ≤ testScale t ^ 2 * (testScale t ^ 4 * (testScale t ^ 60 * tightTime t k η i)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p dim _) (by positivity)
    _ = testScale t ^ 66 * tightTime t k η i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide)) q

theorem pass_room {d : ℕ} (p : 0 < (d:ℝ)) (room : 4*(8*r) ≤ d)
    (h : a ≤ 3/(d:ℝ)) : (r:ℝ)*a ≤ 1/8 := by
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ p]
  have u : (4:ℝ)*(8*r) ≤ d := by exact_mod_cast room
  linarith only [u,show 0 ≤ (r:ℝ) by positivity]

end

/-! A weak operator bound suffices for spread after either one or two tensor contractions. -/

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

variable {Ω : Type} [Fintype Ω] {x : Ω → E}

theorem Selected.wide_spread (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (supp : ∀ j, x j ∈ Pᗮ) (flat : power t 47705000 * ‖mat (raw x)‖ ≤ 1/8)
    (fix : Fixed (relatives v B) id (mat (raw x)) (passTime t k η i)) :
    Spread (t^74275000) (mat (raw x)) := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 74275000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_,room⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  obtain ⟨lo,ge,_,_⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have time := lo.trans (ge.trans (wide_budget z.big lo).1)
  have budget := pass_budget a dim pos.le time
  have pay := (peak_budget a pos dim step lo).2
  obtain ⟨f,l,e⟩ := exists_diagonal (raw_cov en).symm
  obtain ⟨nn,tr,_⟩ := diag_data (raw_cov en) e
  obtain ⟨o,sz,sep,hi,low⟩ := cut_positive (inv_pos.mpr (pow_pos ap 4))
    (show 0 < 5/(2*(finrank ℝ E:ℝ)) by positivity) (peak_half big) nn tr
  rw [Fintype.card_fin] at low
  have stable : Fixed (relatives v B) id (axis f o).starProjection (wideTime t k η i) := by
    intro U h
    have m := e.cut (X:=op U) sep (inv_pos.mpr (pow_pos ap 4)) (fix U h)
    rw [Fintype.card_fin] at m
    exact m.trans budget
  have rank := d.wide_small z cap stop sub (band_rank e supp (by positivity) hi)
    (by rw [axis_rank];omega) stable
  rw [axis_rank] at rank
  have a₀ := (le_add_of_nonneg_right (sq_nonneg _)).trans pay
  exact band_spread e nn mass (by positivity) low (pass_room pos room a₀) rank flat

end

/-! A basis-independent displacement test for the joint rotation of all the array slots. -/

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

open CutGram
variable {Ω D₀ : Type} [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀]
    {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ : Finset D₀}
    {J K : E →L[ℝ] E}

variable {D : Finset (Rot E)}

abbrev rowBasis (Ω D₀ : Type) [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀] :=
  EuclideanSpace.basisFun (Ω → D₀) ℝ

def motion (b₀ : OrthonormalBasis D₀ ℝ E) (x : (Ω → D₀) → E) (U : Rot E) :=
  ‖pack (rowBasis Ω D₀) x - rotateFirst b₀ (rowBasis Ω D₀) U (pack (rowBasis Ω D₀) x)‖

def Steady (D : Finset (Rot E)) (b₀ : OrthonormalBasis D₀ ℝ E) (x : (Ω → D₀) → E)
    (δ : ℝ) := ∀ U ∈ D, 2*motion b₀ x U ≤ δ

omit [FiniteDimensional ℝ E] in
theorem Steady.relax (h : Steady D b₀ x δ) (e : δ ≤ ε) : Steady D b₀ x ε :=
  fun V hv => (h V hv).trans e

theorem Steady.tracks (h : Steady D b₀ x δ) (U : Rot E) (hu : U ∈ D) :
    TracksTest b₀ x U δ := tracked b₀ (rowBasis Ω D₀) x U (h U hu)

theorem Steady.first (h : Steady D b₀ x δ) (en : ∑ j, ‖x j‖^2 ≤ 1) :
    Fixed D id (mat (raw x)) δ := by
  have m : moves D id x δ :=
    ⟨EuclideanSpace ℝ (Ω → D₀),inferInstance,inferInstance,inferInstance,rowBasis Ω D₀,
      fun V hv => ⟨liftRot b₀ (rowBasis Ω D₀) V,h V hv⟩⟩
  exact m.comm en

theorem Steady.pairs (h : Steady D b₀ x δ) (j : Ω) :
    moves D (fun U => congrIsometry U U) (reframe (Sketch.splitAt j D₀) b₀ x) δ :=
  regroup_moves b₀ (rowBasis Ω D₀) D h j

theorem Steady.twin (h : Steady D b₀ x δ) (en : ∑ j, ‖x j‖^2 ≤ 1) (o : Finset Ω) :
    Steady D b₀ (twinRows b₀ o x) (2*δ) := by
  intro U hu
  exact mul_le_mul_of_nonneg_left ((twin_motion b₀ o x (rowBasis Ω D₀)
    (rowBasis (Twin o) D₀) U en).trans (h U hu)) (by norm_num)

end

/-! The displacement tests fit below a single step of the outer clock. -/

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

theorem Selected.time_cost (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    pairScale t * rankTime t k η i ≤ (testScale t)^4 * rankTime t k η i ∧
    (testScale t)^4 * rankTime t k η i ≤ tightTime t k η i ∧
    tightTime t k η i ≤ passTime t k η i ∧
    passTime t k η i ≤ clockAt t η (k+1) := by
  obtain ⟨n,h,_,_⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  obtain ⟨l,_,m,r⟩ := wide_budget z.big n
  obtain ⟨a,_,hi,_⟩ := z.test_room
  obtain ⟨p,_,f⟩ := pair_room z.big
  have x : 1 ≤ testScale t := by linarith
  have y : 1 ≤ pairScale t := by linarith
  have id := n.trans (h.trans l)
  refine ⟨n,mul_le_mul_of_nonneg_right ?_ n,?_,le_mul_of_one_le_left id (one_le_pow₀ x),?_⟩
  · exact (le_self_pow₀ y (by decide : 11 ≠ (0:ℕ))).trans
      (f.trans (le_self_pow₀ x (by decide)))
  · exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ x
      (by decide : 4 ≤ (12:ℕ))).trans hi) n).trans l
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x
    (by decide : 60 ≤ (100:ℕ))) id).trans (m.trans (r.trans
      (rank_range z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2))

end

/-! A nearly invariant harmonic tensor forces a large compressed three-slot covariance. -/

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

variable [Finite I]

theorem Selected.steady_triple (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^74275000) (mat (raw x))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t 20740000 <
      purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) := by
  obtain ⟨_,a,b,c,f⟩ := d.time_cost z (by omega)
  have g := move.relax (a.trans (b.trans (c.trans f)))
  exact d.force_triple z stop ext al en support harm move.pairs ord spread
    (g.first en) g.tracks

end

/-! The second sign test needs no harmonicity assumption and uses the identity projection. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq Ω] [DecidableEq (Rot E)] [Nonempty D₀] [Fintype Ω] in
theorem full_screen (x : (Ω → D₀) → E) (o : Finset Ω) :
    screened univ o ((⊥ : Submodule ℝ E)ᗮ.starProjection ∘ x) = x := by
  ext i
  simp [screened,walshMask,gate,starProjection_eq_self_iff]

theorem Selected.forbid_cuts (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+37 ≤ t)
    (sub : Shrink u v (2^b))
    (en : ∑ j, ‖x j‖^2 = 1)
    (supp : ∀ j, x j ∈ Pᗮ)
    (move : Steady (relatives v B) b₀ x (passTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (flat : power t 47705000 * ‖mat (raw x)‖ ≤ 1/8)
    (cuts : ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) x ≤ invPower t 47704699) : False := by
  have stop₀ : k+1 ≤ t := by omega
  have h := d.wide_spread z cap stop₀ sub (by rw [en];norm_num) en.le supp flat (move.first en.le)
  have e := move.relax (d.time_cost z stop₀).2.2.2.2
  have al : Aligned b₀ univ ⊥ := by intro i;simp [gate,starProjection_eq_self_iff]
  have a : Fixed (relatives v B) id (⊥ : Submodule ℝ E).starProjection (clockAt t η (k+1)) := by
    intro U _
    simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
    exact (z.positive _).le
  rcases z.low_orders (d.keep z.room.1 cap sub) (by omega : k+1+36 ≤ t)
    ord (by simp) a al en.le h (e.first en.le) e.tracks with ⟨o,k₀,f⟩|⟨o,k₀,f⟩
  · rw [full_screen] at f
    exact f.not_ge (cuts o (.inl k₀))
  rw [full_screen] at f
  exact f.not_ge ((cuts o (.inr k₀)).trans
    (invPower_mono (by have := z.big;omega) (by decide)))

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSumOperator -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A Hilbert--Schmidt bound for the energy of arbitrary mixtures with unit weight. -/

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

theorem raw_gram (x : A₀ → E) :
    ‖raw x‖^2 = ∑ i, ∑ j, ⟪x j,x i⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,raw_inner]
  exact sum_congr rfl fun _ _ => raw_energy _ _

theorem raw_unit {x : A₀ → E} (en : ∑ i, ‖x i‖^2 ≤ 1) :
    ‖raw x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (raw_sq x).trans ((mul_le_of_le_one_right (norm_nonneg _) en).trans (raw_small x en))

theorem weighted_energy {x : A₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ → E}
    (ex : ∑ i, ‖x i‖^2 ≤ 1) (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, y j = ∑ i, c j i • x i) :
    (∑ j, ‖y j‖^2)^2 ≤ ‖raw y‖ := by
  have eq : ∑ j, ‖y j‖^2 = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (raw_unit ex))

end

/-! Tracing out one coordinate costs at most its dimension in squared Hilbert--Schmidt norm. -/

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

theorem trace_loss (y : B₀ × C₀ → E) :
    ‖raw (fun j => (WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E))‖^2 ≤
    (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  classical
  rw [raw_gram,raw_gram,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun k j => ∑ l, ⟪y (j,l),y (i,k)⟫^2),mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C₀ => (1:ℝ)) (fun k => ⟪y (j,k),y (i,k)⟫)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
  exact single_le_sum (f:=fun l => ⟪y (j,l),y (i,k)⟫^2)
    (fun _ _ => sq_nonneg _) (mem_univ k)

omit [FiniteDimensional ℝ E] in
theorem tuple_energy (y : B₀ × C₀ → E) :
    ∑ j, ‖(WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E)‖^2 =
      ∑ p, ‖y p‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]

end

/-! The lower bound for the twice-contracted tensor uses only two energy estimates. -/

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

structure Mixing (x : A₀ × C₀ → E) (c : B₀ → A₀ → ℝ) (y : B₀ × C₀ → E) : Prop where
  source : ∑ i, ‖x i‖^2 ≤ 1
  weights : ∑ j, ∑ i, c j i ^ 2 ≤ 1
  formula : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)

theorem Mixing.lower {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) :
    (∑ p, ‖y p‖^2)^4 ≤ (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  let v (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)
  let w (j : B₀) : Rows C₀ E := WithLp.toLp 2 fun k => y (j,k)
  have ex : ∑ i, ‖v i‖^2 ≤ 1 := (tuple_energy x).le.trans h.source
  have e : ∀ j, w j = ∑ i, c j i • v i := by
    intro j
    ext k
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← tuple_energy y]
  exact (pow_le_pow_left₀ (sq_nonneg _) (weighted_energy ex h.weights e) 2).trans (trace_loss y)

end

/-! Cauchy--Schwarz for the source and coefficient arrays, with the unnormalized energy retained. -/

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

omit [FiniteDimensional ℝ E] in
theorem weight_vector (c : A₀ → ℝ) (x : A₀ → E) :
    ‖∑ i, c i • x i‖^2 ≤ (∑ i, c i^2)*(∑ i, ‖x i‖^2) := by
  have h := norm_sum_le (s:=univ) (fun i => c i • x i)
  have e := (pow_le_pow_left₀ (norm_nonneg _) h 2)
  simp only [norm_smul] at e
  refine e.trans ?_
  simpa only [Real.norm_eq_abs,sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖x i‖)

omit [FiniteDimensional ℝ E] in
theorem mixture_mono {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (cost : ∑ j, ∑ i, c j i^2 ≤ 1) (mix : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ ∑ i, ‖x i‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine le_trans (b:=(∑ j, ∑ i, c j i^2)*(∑ i, ∑ k, ‖x (i,k)‖^2)) ?_
    (mul_le_of_le_one_left (by positivity) cost)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mix]
  exact weight_vector (c j) (fun i => x (i,k))

omit [FiniteDimensional ℝ E] in
theorem Mixing.linear {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) (L : E →ₗ[ℝ] F) :
    ∑ j, ‖L (y j)‖^2 ≤ ∑ i, ‖L (x i)‖^2 := by
  exact mixture_mono (x:=L ∘ x) (y:=L ∘ y) h.weights
    (fun j k => by simp only [Function.comp_apply,h.formula,map_sum,map_smul])

end

/-! Equivalent forms of a covariance norm bound, used for flattening a tensor. -/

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

def FrameBound (x : A₀ → E) (a : ℝ) : Prop :=
  ∀ u, ∑ i, ⟪x i,u⟫^2 ≤ a*‖u‖^2

omit [FiniteDimensional ℝ E] in
theorem sq_inner_bound (u v : E) :
    ⟪u,v⟫^2 ≤ ‖u‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u v) 2

omit [FiniteDimensional ℝ E] in
theorem FrameBound.of_sum {x : A₀ → E} (p : 0 ≤ a)
    (op : ∀ f : A₀ → ℝ, ‖∑ i, f i • x i‖^2 ≤ a * ∑ i, f i^2) : FrameBound x a := by
  intro u
  let f := fun i => ⟪x i,u⟫
  change (∑ i, f i ^ 2) ≤ a*‖u‖^2
  have e : ⟪∑ i, f i • x i,u⟫ = ∑ i, f i^2 := by
    simp only [f,sum_inner,real_inner_smul_left,sq]
  have h := (sq_inner_bound _ u).trans (mul_le_mul_of_nonneg_right (op f) (sq_nonneg _))
  rw [e,sq (∑ i, f i^2),mul_right_comm a] at h
  by_cases q : ∑ i, f i^2 = 0
  · rw [q];positivity
  exact le_of_mul_le_mul_right h
    (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm q))

theorem FrameBound.op {x : A₀ → E} (h : FrameBound x a) (p : 0 ≤ a) :
    ‖mat (raw x)‖ ≤ a := by
  apply bilinear_cap _ p
  intro f g
  rw [raw_at,sum_inner,mul_sum,mul_add]
  refine (sum_le_sum (g:=fun i => ⟪x i,f⟫^2 + ⟪x i,g⟫^2) fun i _ => ?_).trans ?_
  · rw [real_inner_smul_left]
    linarith only [sq_nonneg (⟪x i,f⟫-⟪x i,g⟫)]
  rw [sum_add_distrib]
  exact add_le_add (h f) (h g)

end

/-! A bound on a single source slot controls the joint covariance of the mixed rows. -/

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

def Across (x : A₀ × C₀ → E) (a : ℝ) := ∀ f : C₀ → ℝ,
  ∑ i, ‖∑ k, f k • x (i,k)‖^2 ≤ a * ∑ k, f k^2

variable {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem Mixing.slices (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) (j : B₀) :
    FrameBound (fun k => y (j,k)) ((∑ i, c j i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • y (j,k) = ∑ i, c j i • ∑ k, f k • x (i,k) := by
    simp only [h.formula,smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector (c j) (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (g f) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem Mixing.frame (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) :
    FrameBound y a := by
  intro z
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun j _ => h.slices p g j z).trans ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left p h.weights) (sq_nonneg _)

end

/-! The three operator estimates for an array after mixing its columns. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

structure SliceFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop where
  left : ∀ u, ∑ i, ‖adjoint (mat (z i)) u‖^2 ≤ a*‖u‖^2
  right : ∀ u, ∑ i, ‖mat (z i) u‖^2 ≤ a*‖u‖^2

structure TripleFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop extends SliceFlat z a where
  pos : 0 ≤ a
  joint : FrameBound z a

theorem Mixing.slots (h : Mixing x c y) (p : 0 ≤ a) (bound : SliceFlat x a)
    (g : Across x a) : TripleFlat y a := by
  refine ⟨⟨fun u => ?_,fun u => ?_⟩,p,h.frame p g⟩
  · refine le_trans (mixture_mono (x:=fun i => adjoint (mat (x i)) u)
      (y:=fun j => adjoint (mat (y j)) u) h.weights ?_) (bound.left u)
    intro j k
    simp [h.formula,map_sum,map_smul,_root_.sum_apply]
  refine le_trans (mixture_mono (x:=fun i => mat (x i) u)
    (y:=fun j => mat (y j) u) h.weights ?_) (bound.right u)
  intro j k
  simp only [h.formula,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

/-! The row-operator inequality that controls the two crossed flattenings. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

omit [FiniteDimensional ℝ E] in
theorem sum_inner_square (v w : A₀ → E) :
    (∑ i, ⟪v i,w i⟫)^2 ≤ (∑ i, ‖v i‖^2)*(∑ i, ‖w i‖^2) := by
  have h := sq_inner_bound (WithLp.toLp 2 v : Rows A₀ E) (WithLp.toLp 2 w)
  simpa only [← real_inner_self_eq_norm_sq,PiLp.inner_apply] using h

theorem operator_sum (M : A₀ → E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ u, ∑ i, ‖adjoint (M i) u‖^2 ≤ a*‖u‖^2) (v : A₀ → E) :
    ‖∑ i, M i (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  let y := ∑ i, M i (v i)
  have e : ∑ i, ⟪v i,adjoint (M i) y⟫ = ‖y‖^2 := by
    simp only [adjoint_inner_right,← sum_inner]
    exact real_inner_self_eq_norm_sq _
  have b := (sum_inner_square v (fun i => adjoint (M i) y)).trans
    (mul_le_mul_of_nonneg_left (h y) (by positivity))
  rw [e,sq (‖y‖^2),← mul_assoc,mul_comm _ a] at b
  change ‖y‖^2 ≤ _
  by_cases f : ‖y‖ = 0
  · rw [f,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg p (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right b (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm f)) _)

theorem TripleFlat.row (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, mat (z i) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 :=
  operator_sum (fun i => mat (z i)) t.pos t.left v

theorem TripleFlat.column (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, adjoint (mat (z i)) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  apply operator_sum _ t.pos
  simpa only [adjoint_adjoint] using t.right

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthTileBound -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A four-slot tensor given by the covariance of the matrix slices. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

def doubleRow (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) :=
  ∑ l, ⟪mat (z l) (b₀ j),b₀ k⟫ • mat (z l) (b₀ i)

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E)

theorem double_pairing (i j k l : D₀) :
    ⟪doubleRow b₀ z i j k,b₀ l⟫ = ⟪doubleRow b₀ z j i l,b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_vector (i j k : D₀) :
    doubleRow b₀ z i j k = mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [doubleRow,raw_at,map_sum,map_smul,_root_.sum_apply,smul_apply,mat_inner]

theorem double_left (v : D₀ → E) (j k : D₀) :
    ∑ i, ⟪doubleRow b₀ z i j k,v i⟫ = ⟪mat (mat (raw z) (pack b₀ v)) (b₀ j),b₀ k⟫ := by
  simp only [double_vector,← pack_at b₀ v]
  rw [← pair_inner b₀]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),pack b₀ v⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (pack b₀ v)⟫ := raw_symm z _ _
  rw [h,mat_inner]
  exact real_inner_comm (mat (raw z) (pack b₀ v)) (b₀ k ⊗ₜ[ℝ] b₀ j)

end

/-! The mass and the first two-by-two flattening of the order-four tensor. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

theorem double_mass (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) :
    ∑ i, ∑ j, ∑ k, ‖doubleRow b₀ z i j k‖^2 = ‖raw z‖^2 := by
  rw [sum_comm,pair_norm (b₀.tensorProduct b₀),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',pair_norm b₀]
  simp only [double_vector]

theorem TripleFlat.direct (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ j, ∑ k, (∑ i, ⟪doubleRow b₀ z i j k,v i⟫)^2 ≤ a^2 * ∑ i, ‖v i‖^2 := by
  simp only [double_left,b₀.sum_sq_inner_left]
  rw [← pair_norm b₀,← pack_norm b₀,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mat (raw z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (t.joint.op t.pos) (norm_nonneg _))) 2

end

/-! Coordinate formulas for the two crossed pairings of the four slots. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (v : D₀ → E)

def hit (i : D₀) (l : A₀) :=
  adjoint (mat (pack b₀ v)) (mat (z l) (b₀ i))

omit [Fintype A₀] in
theorem hit_eval (i j : D₀) (l : A₀) :
    ⟪b₀ j,hit b₀ z v i l⟫ = ⟪mat (z l) (b₀ i),v j⟫ := by
  rw [hit,adjoint_inner_right,pack_at,real_inner_comm]

theorem double_middle (i k : D₀) :
    ∑ j, ⟪doubleRow b₀ z i j k,v j⟫ =
    ⟪∑ l, mat (z l) (hit b₀ z v i l),b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← b₀.sum_repr' (hit b₀ z v i l)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hit_eval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_last (i j : D₀) :
    ∑ k, ⟪doubleRow b₀ z i j k,v k⟫ =
    ⟪∑ l, adjoint (mat (z l)) (hit b₀ z v i l),b₀ j⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [adjoint_inner_left,real_inner_comm (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  rw [← b₀.sum_inner_mul_inner (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  simp only [hit_eval]

end

/-! Both crossed flattenings have norm at most the single-slot bound. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

theorem TripleFlat.hit_total (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ l, ‖hit b₀ z v i l‖^2 ≤ a * ∑ i, ‖v i‖^2 := by
  have e (i l) : ‖hit b₀ z v i l‖^2 =
      ∑ j, ⟪b₀ i,adjoint (mat (z l)) (v j)⟫^2 := by
    rw [← b₀.sum_sq_inner_right (hit b₀ z v i l)]
    simp only [hit_eval,adjoint_inner_right]
  simp only [e]
  rw [sum_comm,mul_sum]
  conv_lhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact sum_le_sum fun j _ => t.left (v j)

theorem TripleFlat.middle (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ k, (∑ j, ⟪doubleRow b₀ z i j k,v j⟫)^2 ≤ a^2 * ∑ j, ‖v j‖^2 := by
  simp only [double_middle,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.row (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

theorem TripleFlat.last (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ j, (∑ k, ⟪doubleRow b₀ z i j k,v k⟫)^2 ≤ a^2 * ∑ k, ‖v k‖^2 := by
  simp only [double_last,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.column (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

end

/-! Each marginal of the squared two-slot covariance is bounded by the square of the slot bound. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

theorem TripleFlat.first_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (u ⊗ₜ[ℝ] b₀ i)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (u ⊗ₜ[ℝ] b₀ i) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,u ⊗ₜ[ℝ] b₀ i⟫ = ⟪b₀ i,adjoint (mat (z l)) u⟫ := by
    rw [adjoint_inner_right,mat_inner]
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact t.left u

theorem TripleFlat.next_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (b₀ i ⊗ₜ[ℝ] u)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (b₀ i ⊗ₜ[ℝ] u) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,b₀ i ⊗ₜ[ℝ] u⟫ = ⟪mat (z l) u,b₀ i⟫ := (mat_inner _ _ _).symm
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_left]
  exact t.right u

theorem double_flip (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) (u : E) :
    ⟪doubleRow b₀ z i j k,u⟫ = ⟪mat (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ j),b₀ k⟫ := by
  rw [double_vector,mat_inner]
  conv_rhs => rw [mat_inner]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),u ⊗ₜ[ℝ] b₀ i⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (u ⊗ₜ[ℝ] b₀ i)⟫ := raw_symm z _ _
  rw [h]
  exact real_inner_comm (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ k ⊗ₜ[ℝ] b₀ j)

theorem TripleFlat.output (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E) (u : E) :
    ∑ i, ∑ j, ∑ k, ⟪doubleRow b₀ z i j k,u⟫^2 ≤ a^2*‖u‖^2 := by
  simp only [double_flip,b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.first_sq b₀ u

end

/-! Synthesis in the three input coordinates of the double contraction. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (g : D₀ → ℝ)

def lin (b : OrthonormalBasis D₀ ℝ E) (f : D₀ → ℝ) := ∑ i, f i • b i

omit [FiniteDimensional ℝ E] in
theorem lin_entry (i : D₀) : ⟪b₀ i,lin b₀ g⟫ = g i := by
  classical
  rw [lin,inner_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,b₀.orthonormal.norm_eq_one,
      one_pow,mul_one]
  intro j _ h
  rw [real_inner_smul_right,b₀.orthonormal.2 (Ne.symm h),mul_zero]

omit [FiniteDimensional ℝ E] in
theorem lin_norm : ‖lin b₀ g‖^2 = ∑ i, g i^2 := by
  rw [← b₀.sum_sq_inner_right (lin b₀ g)]
  simp only [lin_entry]

theorem double_first_vector (j k : D₀) :
    ∑ i, g i • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (lin b₀ g) := by
  simp only [lin,map_sum,map_smul,double_vector]

theorem double_second_vector (i k : D₀) :
    ∑ j, g j • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] lin b₀ g)) (b₀ i) := by
  simp only [lin,tmul_sum,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

theorem double_third_vector (i j : D₀) :
    ∑ k, g k • doubleRow b₀ z i j k =
      mat (mat (raw z) (lin b₀ g ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [lin,sum_tmul,TensorProduct.smul_tmul,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

end

/-! All three input directions obey the same covariance bound as the output direction. -/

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

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

variable (b₀ : OrthonormalBasis D₀ ℝ E) (g : D₀ → ℝ)

theorem TripleFlat.first_vector (t : TripleFlat z a) :
    ∑ j, ∑ k, ‖∑ i, g i • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ i, g i^2 := by
  have h (j k l : D₀) :
      ⟪∑ i, g i • doubleRow b₀ z i j k,b₀ l⟫ =
      ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫ := by
    rw [← double_second_vector]
    simp only [sum_inner,real_inner_smul_left]
    exact sum_congr rfl fun i _ => congrArg (fun w => g i*w) (double_pairing b₀ z i j k l)
  have m (j k) :
      ‖∑ i, g i • doubleRow b₀ z i j k‖^2 =
      ∑ l, ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫^2 := by
    rw [← b₀.sum_sq_inner_left (∑ i, g i • doubleRow b₀ z i j k)]
    simp only [h]
  simp only [m]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm,← lin_norm b₀ g]
  simp only [b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.middle_vector (t : TripleFlat z a) :
    ∑ i, ∑ k, ‖∑ j, g j • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ j, g j^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_second_vector,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.last_vector (t : TripleFlat z a) :
    ∑ i, ∑ j, ‖∑ k, g k • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ k, g k^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_third_vector,← pair_norm b₀]
  exact t.first_sq b₀ _

end

/-! Bound a selected purity using a norm estimate tested against an arbitrary row of vectors. -/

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

theorem tile_bound [FiniteDimensional ℝ F] {e : (Ω → D₀) ≃ A₀ × B₀}
    (fit : Cooperates o e) (b : OrthonormalBasis A₀ ℝ F) (p : 0 ≤ a)
    (h : FrameBound (tile e b u) a) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  rw [block_purity (split_cooperates o),← block_purity fit,tile_purity e b]
  exact (raw_sq _).trans ((mul_le_mul_of_nonneg_right (h.op p)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by rw [tile_total]))

theorem vector_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ v : A₀ → E, ∑ j, (∑ i, ⟪g i j,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun A₀ ℝ
  apply tile_bound fit b p
  intro Y
  have h (j) : ⟪tile e b u j,Y⟫ = ∑ i, ⟪g i j,mat Y (b i)⟫ := by
    rw [pair_inner b]
    simp only [tile,pack_at,eq,Equiv.apply_symm_apply]
  simp only [h]
  rw [pair_norm b]
  exact test (fun i => mat Y (b i))

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthThreeMass -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The complementary purity is controlled by the norm of scalar combinations of those same rows. -/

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

omit [Fintype D₀] [Fintype A₀] [Fintype B₀] in
theorem reverse_frame (fit : Cooperates o e) :
    Cooperates oᶜ (e.trans (Equiv.prodComm _ _)) := by
  intro x y
  change exchange oᶜ x y = e.symm ((e x).1,(e y).2)
  rw [← fit y x]
  funext i
  by_cases h : i ∈ o <;> simp [exchange,h]

theorem scalar_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ f : A₀ → ℝ, ∑ j, ‖∑ i, f i • g i j‖^2 ≤ a*∑ i, f i^2) :
    purity (splitSet oᶜ D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun B₀ ℝ
  apply tile_bound (reverse_frame fit) b p
  apply FrameBound.of_sum p
  intro f
  rw [pair_norm b]
  have m (i j) : mat (tile (e.trans (Equiv.prodComm _ _)) b u i) (b j) = g i j := by
    rw [tile,pack_at]
    change u (e.symm (i,j)) = g i j
    rw [eq,Equiv.apply_symm_apply]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,m]
  exact test f

end

/-! Coordinates for three input slots in the sampling test. -/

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

structure ThreeIndex (i j k : Ω) : Prop where
  ab : i ≠ j
  ac : i ≠ k
  bc : j ≠ k
  all : ∀ l : Ω, l = i ∨ l = j ∨ l = k

variable {i₀ j₀ k₀ : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.swap (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex j₀ i₀ k₀ :=
  ⟨Ne.symm w.ab,w.bc,w.ac,fun l => by have := w.all l;tauto⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.last (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex k₀ i₀ j₀ :=
  ⟨Ne.symm w.ac,Ne.symm w.bc,w.ab,fun l => by have := w.all l;tauto⟩

def ThreeIndex.coords (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    (Ω → D₀) ≃ D₀ × D₀ × D₀ where
  toFun x := (x i₀,x j₀,x k₀)
  invFun v l := if l = i₀ then v.1 else if l = j₀ then v.2.1 else v.2.2
  left_inv x := by
    funext l
    rcases w.all l with h|h|h <;> rw [h] <;>
      simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]
  right_inv v := by simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]

omit [Fintype Ω] [Fintype D₀] in
theorem ThreeIndex.coop (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    Cooperates {i₀} (w.coords D₀) := by
  intro x y
  apply (w.coords D₀).injective
  rw [Equiv.apply_symm_apply]
  change (exchange {i₀} x y i₀,exchange {i₀} x y j₀,exchange {i₀} x y k₀) =
    (y i₀,x j₀,x k₀)
  simp [exchange,Ne.symm w.ab,Ne.symm w.ac]

end

/-! A vector and scalar estimate for each slot suffice for every proper cut. -/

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

def BothCuts (u : (Ω → D₀) → E) (i : Ω) (a : ℝ) :=
  ∀ o : Finset Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ →
    purity (splitSet o D₀) u ≤ a*∑ x, ‖u x‖^2

theorem ThreeIndex.bounds (w : ThreeIndex i₀ j₀ k₀) (p : 0 ≤ a)
    (h : D₀ → D₀ → D₀ → E)
    (eq : ∀ x, u x = h (x i₀) (x j₀) (x k₀))
    (test : ∀ v : D₀ → E, ∑ j, ∑ k, (∑ i, ⟪h i j k,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2)
    (dual : ∀ g : D₀ → ℝ, ∑ j, ∑ k, ‖∑ i, g i • h i j k‖^2 ≤ a*∑ i, g i^2) :
    BothCuts u i₀ a := by
  let f := fun i (v : D₀×D₀) => h i v.1 v.2
  rintro o (rfl|rfl)
  · apply vector_cut (g:=f) (w.coop D₀) p eq
    intro v
    rw [Fintype.sum_prod_type]
    exact test v
  apply scalar_cut (g:=f) (w.coop D₀) p eq
  intro g
  rw [Fintype.sum_prod_type]
  exact dual g

end

/-! All six proper cuts of the four-slot tensor, in the slot order used by the sign test. -/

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

omit [Fintype D₀] in
theorem ThreeIndex.index (w : ThreeIndex i₀ j₀ k₀) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    ∃ i : Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ := by
  rcases h with h|h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    exact ⟨i,.inl hi⟩
  have e : (univ : Finset Ω) = {i₀,j₀,k₀} := by
    ext l
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using w.all l
  have a : Fintype.card Ω = 3 := by
    rw [← card_univ,e]
    simp [w.ab,w.ac,w.bc]
  obtain ⟨i,hi⟩ := card_eq_one.mp (show oᶜ.card = 1 by rw [card_compl,a,h])
  exact ⟨i,.inr (by rw [← hi,compl_compl])⟩

theorem TripleFlat.cuts (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    purity (splitSet o D₀) u ≤ a^2 * ∑ x, ‖u x‖^2 := by
  obtain ⟨i,m⟩ := w.index o h
  rcases w.all i with rfl|rfl|rfl
  · exact w.bounds (sq_nonneg _) (doubleRow b₀ z) eq
      (t.direct b₀) (t.first_vector b₀) o m
  · exact w.swap.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j i k) eq
      (t.middle b₀) (t.middle_vector b₀) o m
  exact w.last.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j k i) eq
    (t.last b₀) (t.last_vector b₀) o m

end

/-! The contraction preserves a quantitative amount of mass and has a bounded output covariance. -/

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

theorem ThreeIndex.sum (w : ThreeIndex i₀ j₀ k₀)
    (g : D₀ → D₀ → D₀ → ℝ) :
    (∑ x : Ω → D₀, g (x i₀) (x j₀) (x k₀)) = ∑ i, ∑ j, ∑ k, g i j k := by
  have a := (w.coords D₀).sum_comp (fun y => g y.1 y.2.1 y.2.2)
  simp only [Fintype.sum_prod_type] at a
  exact a

theorem ThreeIndex.energy (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    ∑ x, ‖u x‖^2 = ‖raw z‖^2 := by
  simp only [eq]
  exact (w.sum (fun i j k => ‖doubleRow b₀ z i j k‖^2)).trans (double_mass b₀ z)

theorem TripleFlat.first_bound (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    FrameBound u (a^2) := by
  intro y
  simp only [eq]
  exact (w.sum (fun i j k => ⟪doubleRow b₀ z i j k,y⟫^2)).le.trans (t.output b₀ y)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthNoFourth -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Exact scaling of the variance terms, the first covariance and the displacement. -/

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

variable {v : C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem scale_energy (r : ℝ) (v : C₀ → E) :
    ∑ i, ‖r • v i‖^2 = r^2 * ∑ i, ‖v i‖^2 := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_sum]

omit [FiniteDimensional ℝ E] in
theorem FrameBound.scale (h : FrameBound v a) (r : ℝ) :
    FrameBound (fun i => r • v i) (r^2*a) := by
  intro y
  simp only [real_inner_smul_left,mul_pow,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [Fintype C₀] in
theorem scale_purity (e : C₀ ≃ A₀ × B₀) (v : C₀ → E) (r : ℝ) :
    purity e (fun i => r • v i) = (r^2)^2 * purity e v := by
  let w : C₀ → E := fun i => r • v i
  have a (j : A₀ × A₀) : mixedRows e w w j = r^2 • mixedRows e v v j := by
    rw [mixedRows,mixedRows,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,TensorProduct.smul_tmul,tmul_smul,smul_smul,sq]
  rw [← mixedMass_self,← mixedMass_self e v,mixedMass,mixedMass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [a,norm_smul,mul_pow,Real.norm_of_nonneg (sq_nonneg _)]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq D₀]
    {b₀ : OrthonormalBasis D₀ ℝ E} {u : (Ω → D₀) → E} {D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem Steady.scale (h : Steady D b₀ u δ) (p : 0 ≤ a) :
    Steady D b₀ (fun i => a • u i) (a*δ) := by
  have e : pack (rowBasis Ω D₀) (fun i => a • u i) = a • pack (rowBasis Ω D₀) u := by
    simp only [pack,TensorProduct.smul_tmul,tmul_smul,smul_sum]
  intro U hu
  rw [motion,e,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h U hu) p

end

/-! Renormalization after the two contractions, with explicit allowance for the mass lost. -/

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

theorem normalization {m c : ℝ} (p : 0 < c) (h : 1 ≤ c*m) :
    ∃ r : ℝ, 0 < r ∧ r^2*m = 1 ∧ r^2 ≤ c := by
  have mp : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le h) p.le
  refine ⟨(Real.sqrt m)⁻¹,by positivity,?_,?_⟩
  · rw [inv_pow,Real.sq_sqrt mp.le,inv_mul_cancel₀ mp.ne']
  rw [inv_pow,Real.sq_sqrt mp.le,← one_div,div_le_iff₀ mp]
  exact h

theorem normalization_margin (big : 120000000 ≤ t) :
    power t 47705000 * invPower t 47755000 ≤ 1/8 ∧
    invPower t 47755000 ≤ invPower t 47704699 := by
  have b : 6000001 ≤ t := by omega
  exact ⟨(power_inv_bound b (by decide : 47705000+1 ≤ 47755000)).trans
    ((invPower_tiny b le_rfl).trans (by norm_num)),invPower_mono b (by decide)⟩

end

/-! Cardinality of a three-slot index set. -/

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

variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem ThreeIndex.card (w : ThreeIndex i₀ j₀ k₀) : Fintype.card Ω = 3 := by
  have e : univ = ({i₀,j₀,k₀} : Finset Ω) := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact w.all x
  rw [← card_univ,e]
  simp [w.ab,w.ac,w.bc]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthChartEnergy -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! An explicit coordinate chart on the complement of one input. -/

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

abbrev lone (w : Ω) : ↥({w} : Finset Ω) := ⟨w,by simp⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_eq (j : ↥({tag} : Finset Ω)) : j = lone tag :=
  Subtype.ext (mem_singleton.mp j.property)

def singleCoord (w : Ω) (D₀ : Type) : (↥({w} : Finset Ω) → D₀) ≃ D₀ where
  toFun f := f (lone w)
  invFun d _ := d
  left_inv f := by funext j;exact congrArg f (lone_eq j).symm
  right_inv _ := rfl

def loneChart (w : Ω) (D₀ : Type) : (Ω → D₀) ≃ D₀ × (Vacant {w} → D₀) :=
  (splitSet {w} D₀).trans (Equiv.prodCongr (singleCoord w D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem lone_chart (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    loneChart tag D₀ ((splitSet {tag} D₀).symm (f,g)) = (f (lone tag),g) := by
  simp only [loneChart,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def Listed (tag : Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (L : (Vacant {tag} → D₀) ≃ A₀) (z : A₀ → E ⊗[ℝ] E) : Prop :=
  ∀ f, u f = mat (z (L ((loneChart tag D₀ f).2))) (b₀ (loneChart tag D₀ f).1)

end

/-! Tracing out all but two slots of a listed tensor gives its four-slot contraction. -/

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

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.coord (h : Listed tag b₀ u L z)
    (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    u ((splitSet {tag} D₀).symm (f,g)) = mat (z (L g)) (b₀ (f (lone tag))) := by
  rw [h _,lone_chart]

theorem Listed.energy (h : Listed tag b₀ u L z) :
    ∑ i, ‖u i‖^2 = ∑ i, ‖z i‖^2 := by
  rw [← (loneChart tag D₀).symm.sum_comp,Fintype.sum_prod_type,sum_comm,← L.sum_comp]
  simp only [h _,Equiv.apply_symm_apply,pair_norm b₀]

abbrev leftSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inl (lone tag))
abbrev rightSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inr (lone tag))
abbrev lastSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inr ()

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_three (tag : Ω) : ThreeIndex (leftSlot tag) (rightSlot tag) (lastSlot tag) := by
  refine ⟨by simp [leftSlot,rightSlot],by simp [leftSlot,lastSlot],
    by simp [rightSlot,lastSlot],?_⟩
  rintro ((i|j)|⟨⟩)
  · rw [lone_eq i];exact Or.inl rfl
  · rw [lone_eq j];exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem Listed.twin (h : Listed tag b₀ u L z) (x : Twin ({tag} : Finset Ω) → D₀) :
    twinRows b₀ {tag} u x =
      doubleRow b₀ z (x (leftSlot tag)) (x (rightSlot tag)) (x (lastSlot tag)) := by
  rw [twinRows,mixedRows_basis,doubleRow,← L.sum_comp]
  simp only [h.coord]
  rfl

end

/-! The partial trace of the squared covariance cannot meet the three marginal bounds. -/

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

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem twin_support (supp : ∀ j, x j ∈ P) (b₀ : OrthonormalBasis D₀ ℝ E)
    (o : Finset Ω) (f : Twin o → D₀) : twinRows b₀ o x f ∈ P := by
  rw [twinRows,mixedRows_basis]
  exact P.sum_mem fun j _ => P.smul_mem _ (supp _)

end

/-! Splitting two inputs into ordered coordinates, and removing one of them from a reduced covariance. -/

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

structure TwoIndex (i j : Ω) : Prop where
  ne : i ≠ j
  all : ∀ k, k = i ∨ k = j

omit [Fintype Ω] in
theorem choose_pair (q : o.card = 2) : ∃ i j : ↥o, TwoIndex i j := by
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp q
  refine ⟨⟨i,by simp⟩,⟨j,by simp⟩,fun e => n (congrArg Subtype.val e),?_⟩
  intro k
  rcases mem_insert.mp k.property with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.mp h))

variable {i j : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.swap (h : TwoIndex i j) : TwoIndex j i :=
  ⟨Ne.symm h.ne,fun k => (h.all k).symm⟩

def TwoIndex.coords (h : TwoIndex i j) (D₀ : Type) : (Ω → D₀) ≃ D₀ × D₀ where
  toFun f := (f i,f j)
  invFun x k := if k = i then x.1 else x.2
  left_inv f := by funext k;rcases h.all k with e|e <;> simp [e,Ne.symm h.ne]
  right_inv x := by simp [Ne.symm h.ne]

abbrev leading (i : Ω) : Twin Ω := .inl (.inl i)

def TwoIndex.rest (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {leading i} → D₀) ≃ ((Ω → D₀) × D₀) × D₀ where
  toFun g :=
    ((fun k => g ⟨.inl (.inr k),by simp [leading]⟩,g ⟨.inr (),by simp [leading]⟩),
      g ⟨leading j,by simp [leading,Ne.symm h.ne]⟩)
  invFun x a := match a.val with
    | .inl (.inl _) => x.2
    | .inl (.inr k) => x.1.1 k
    | .inr _ => x.1.2
  left_inv g := by
    funext a
    rcases a with ⟨((k|k)|⟨⟩),p⟩
    · rcases h.all k with rfl|rfl
      · exact (p (mem_singleton_self _)).elim
      · rfl
    · rfl
    · rfl
  right_inv _ := rfl

end

/-! Flatten the original array along two of its inputs and expand the covariance using its remaining columns. -/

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

def TwoIndex.chart (h : TwoIndex i j) (D₀ : Type) :
    (Ω → D₀) ≃ (D₀ × D₀) × (Vacant o → D₀) :=
  (splitSet o D₀).trans (Equiv.prodCongr (h.coords D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.read (h : TwoIndex i j) (x : Ω → D₀) :
    h.chart D₀ x = ((x i,x j),(splitSet o D₀ x).2) := rfl

def TwoIndex.source (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : (Vacant o → D₀) × D₀) :=
  pack b₀ fun a => u ((h.chart D₀).symm ((a,l.2),l.1))

def columns (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (l : (↥o → D₀) × D₀) (r : Vacant o → D₀) :=
  ⟪u ((splitSet o D₀).symm (l.1,r)),b₀ l.2⟫

def TwoIndex.combo (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : ((↥o → D₀) × D₀) × D₀) :=
  ∑ r, columns o b₀ u l.1 r • h.source b₀ u (r,l.2)

theorem TwoIndex.listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed (leading i) b₀ (twinRows b₀ o u) (h.rest D₀) (h.combo b₀ u) := by
  intro f
  rw [twinRows,mixedRows_basis,combo,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_apply,source,pack_at]
  have eq : (h.coords D₀).symm (f (leading i),f (leading j)) =
      fun k => f (leading k) := (h.coords D₀).symm_apply_eq.mpr rfl
  change columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((fun k => f (leading k)),r)) =
    columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((h.coords D₀).symm (f (leading i),f (leading j)),r))
  rw [eq]

end

/-! The source and the weights have exactly the squared norm of the original tensor. -/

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

theorem TwoIndex.source_energy (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ‖h.source b₀ u l‖^2 = ∑ l, ‖u l‖^2 := by
  rw [← (h.chart D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,source,pack_norm]
  rw [sum_comm (s:=univ) (f:=fun a : D₀ => fun b : D₀ =>
    ∑ r, ‖u ((h.chart D₀).symm ((a,b),r))‖^2)]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

omit [FiniteDimensional ℝ E] in
theorem columns_energy (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ∑ r, columns o b₀ u l r ^ 2 = ∑ l, ‖u l‖^2 := by
  rw [← (splitSet o D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,columns]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => b₀.sum_sq_inner_left _

theorem TwoIndex.mixing (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ l, ‖u l‖^2 ≤ 1) :
    Mixing (h.source b₀ u) (columns o b₀ u) (h.combo b₀ u) :=
  ⟨(h.source_energy b₀ u).le.trans en,(columns_energy o b₀ u).le.trans en,fun _ _ => rfl⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthAcrossChart -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! In the actual contraction the grouped source has the exact purity charged by its columns. -/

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

def groupedRows (x : A₀ × C₀ → E) (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)

theorem TwoIndex.retained (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ‖raw (groupedRows (h.source b₀ u))‖^2 = purity (splitSet o D₀) u := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫ := by
    simp only [groupedRows, PiLp.inner_apply, source, pack_inner]
    rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
    rfl
  rw [raw_gram,purity,Fintype.sum_prod_type]
  simp only [he,← real_inner_self_eq_norm_sq,part,sum_inner,inner_sum,pairs,join,
    inner_tmul]
  simp only [sq,sum_mul_sum]
  symm
  exact swap_sums (fun a c z y =>
    ⟪u ((splitSet o D₀).symm (a,y)),u ((splitSet o D₀).symm (a,z))⟫ *
    ⟪u ((splitSet o D₀).symm (c,y)),u ((splitSet o D₀).symm (c,z))⟫)

end

/-! Match the two-input chart with the standard reframe at each one of its inputs. -/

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

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.diff (h : TwoIndex i j) : j.val ≠ i.val :=
  fun e => h.ne (Subtype.ext e.symm)

omit [Fintype Ω] [DecidableEq Ω] in
theorem vacant_ne (r : Vacant o) (i : ↥o) : r.val ≠ i.val :=
  fun e => r.prop (e.symm ▸ i.prop)

def TwoIndex.tail (h : TwoIndex i j) (D₀ : Type) :
    ({l // l ≠ i.val} → D₀) ≃ (Vacant o → D₀) × D₀ where
  toFun g := (fun r => g ⟨r.val,vacant_ne r i⟩,g ⟨j.val,h.diff⟩)
  invFun f k := if e : k.val ∈ o then f.2 else f.1 ⟨k.val,e⟩
  left_inv g := by
    funext k
    by_cases e : k.val ∈ o
    · simp only [dite_eq_left e]
      rcases h.all ⟨k.val,e⟩ with a|a
      · exact (k.prop (congrArg Subtype.val a)).elim
      · exact congrArg g (Subtype.ext (congrArg (fun x : ↥o => x.val) a.symm))
    · exact dite_eq_right e
  right_inv f := by
    apply Prod.ext
    · funext r
      exact dite_eq_right r.prop
    · exact dite_eq_left j.prop

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.combine (h : TwoIndex i j) (a : D₀) (g : {l // l ≠ i.val} → D₀) :
    (h.chart D₀).symm ((a,(h.tail D₀ g).2),(h.tail D₀ g).1) =
      (Sketch.splitAt i.val D₀).symm (a,g) := by
  apply (h.chart D₀).symm_apply_eq.mpr
  have eq (x : Ω → D₀) : h.chart D₀ x =
      (((Sketch.splitAt i.val D₀ x).1,(h.tail D₀ (Sketch.splitAt i.val D₀ x).2).2),
        (h.tail D₀ (Sketch.splitAt i.val D₀ x).2).1) := rfl
  rw [eq,Equiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [Fintype Ω] in
theorem TwoIndex.single (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (g : {l // l ≠ i.val} → D₀) :
    h.source b₀ u (h.tail D₀ g) = reframe (Sketch.splitAt i.val D₀) b₀ u g := by
  simp only [source,reframe,h.combine]

end

/-! The unused input can be bounded by reversing the two-input chart. -/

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

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.flip (h : TwoIndex i j) (a b : D₀) (r : Vacant o → D₀) :
    (h.chart D₀).symm ((a,b),r) = (h.swap.chart D₀).symm ((b,a),r) := by
  have e (x : Ω → D₀) : h.chart D₀ x =
      (((h.swap.chart D₀ x).1.2,(h.swap.chart D₀ x).1.1),(h.swap.chart D₀ x).2) := rfl
  apply (h.chart D₀).symm_apply_eq.mpr
  rw [e,Equiv.apply_symm_apply]

theorem TwoIndex.across (h : TwoIndex i j)
    (flat : SliceFlat (h.swap.source b₀ u) a) : Across (h.source b₀ u) a := by
  intro f
  have r := flat.right (lin b₀ f)
  rw [lin_norm,Fintype.sum_prod_type] at r
  refine le_trans (le_of_eq ?_) r
  refine sum_congr rfl fun y _ => ?_
  rw [pair_norm b₀]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,source,lin,pack_at,h.flip]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthTwoScreens -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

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

theorem Selected.moving_slots (d : Selected t k (t^74892700) s B J K η i u P)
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
  have p := power_pos b 47704700
  have room := (power_mono b (by decide : 47704700 ≤ (74349000:ℕ))).trans
    (show power t 74349000 ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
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

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem masked_energy (C : Submodule ℝ E) (o : Finset Ω) (z₀ : Finset D₀)
    (x : (Ω → D₀) → E) :
    ∑ l, ‖screened z₀ o (Cᗮ.starProjection ∘ x) l‖^2 ≤ ∑ l, ‖x l‖^2 := by
  refine sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [screened,norm_smul,Function.comp_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Cᗮ.norm_starProjection_apply_le _)
  rw [walshMask,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => by rw [gate];split <;> simp)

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

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassCut -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The trace eaten by a high spectral subspace is controlled by the squared norm. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {r₁ : Finset ι} {y : A₀ → E}

theorem axis_energy (f : OrthonormalBasis ι ℝ E) (r₁ : Finset ι) (v : E) :
    ‖(axis f r₁).starProjection v‖^2 = ∑ i ∈ r₁, ⟪v,f i⟫^2 := by
  classical
  rw [← f.sum_sq_inner_left]
  rw [← sum_subset (s₁:=r₁) (s₂:=univ) (f:=fun i => ⟪(axis f r₁).starProjection v,f i⟫^2)
    (subset_univ _) (by
      intro i _ hi
      rw [inner_starProjection_left_eq_right,axis_proj,ite_eq_right hi,zero_smul]
      simp)]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_starProjection_left_eq_right,axis_proj,ite_eq_left hi,one_smul]

theorem axis_trace (d : Diagonal f (mat (raw y)) l) (r₁ : Finset ι) :
    ∑ j, ‖(axis f r₁).starProjection (y j)‖^2 = ∑ i ∈ r₁, l i := by
  simp_rw [axis_energy]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← raw_energy,diag_entry d]

theorem axis_cost (d : Diagonal f (mat (raw y)) l)
    (high : ∀ i ∈ r₁, a < l i) (p : 0 ≤ a) :
    a*(∑ j, ‖(axis f r₁).starProjection (y j)‖^2) ≤ ‖raw y‖^2 := by
  rw [axis_trace d,pair_norm f,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ r₁) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun i hi => ?_
  have u := p.trans_lt (high i hi)
  rw [d.eval,norm_smul,f.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,abs_of_pos u,sq]
  exact mul_le_mul_of_nonneg_right (high i hi).le u.le

theorem axis_frame (d : Diagonal f (mat (raw y)) l)
    (lo : ∀ i ∉ r₁, l i ≤ a) (p : 0 ≤ a) :
    FrameBound ((axis f r₁)ᗮ.starProjection ∘ y) a := by
  intro x
  simp only [Function.comp_apply,inner_starProjection_left_eq_right]
  rw [← raw_energy]
  have e := low_quad d lo (proj_mem (axis f r₁)ᗮ x)
  exact e.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((axis f r₁)ᗮ.norm_starProjection_apply_le _) _) p)

end

/-! A spectral truncation reduces the covariance in every direction. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {r₁ : Finset ι} {y : A₀ → E}

theorem axis_smaller (d : Diagonal f (mat (raw y)) l) (r₁ : Finset ι) (x : E) :
    ∑ j, ⟪(axis f r₁)ᗮ.starProjection (y j),x⟫^2 ≤ ∑ j, ⟪y j,x⟫^2 := by
  classical
  simp only [inner_starProjection_left_eq_right]
  rw [← raw_energy,← raw_energy,eval_quad d,eval_quad d]
  refine sum_le_sum fun i _ => ?_
  have p : 0 ≤ l i := by
    rw [← diag_entry d,raw_energy]
    exact sum_nonneg fun j _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ p
  rw [starProjection_orthogonal_val,inner_sub_right,← inner_starProjection_left_eq_right,axis_proj]
  split
  · rw [one_smul,sub_self]
    simpa using sq_nonneg ⟪f i,x⟫
  simp

end

/-! Spectral truncation preserves the support and both marginal bounds. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {r₁ : Finset ι} {y : A₀ → E}

theorem axis_keep (d : Diagonal f (mat (raw y)) l) (hi : ∀ i ∈ r₁, 0 < l i)
    (supp : ∀ j, y j ∈ P) (j : A₀) : (axis f r₁)ᗮ.starProjection (y j) ∈ P := by
  have r : axis f r₁ ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,h⟩,rfl⟩
    have m : mat (raw y) ((l i)⁻¹ • f i) ∈ P := by
      rw [raw_at]
      exact P.sum_mem fun j _ => P.smul_mem _ (supp j)
    rw [map_smul,d.eval,inv_smul_smul₀ (hi _ h).ne'] at m
    exact m
  rw [starProjection_orthogonal_val]
  exact P.sub_mem (supp _) (r (proj_mem _ _))

theorem SliceFlat.trim {f : OrthonormalBasis ι ℝ (E ⊗[ℝ] E)} {y : A₀ → E ⊗[ℝ] E}
    (h : SliceFlat y a) (d : Diagonal f (mat (raw y)) l)
    (b₀ : OrthonormalBasis D₀ ℝ E) (r₁ : Finset ι) :
    SliceFlat ((axis f r₁)ᗮ.starProjection ∘ y) a := by
  refine ⟨fun x => le_trans ?_ (h.left x),fun x => le_trans ?_ (h.right x)⟩
  · simp only [Function.comp_apply,← b₀.sum_sq_inner_left,adjoint_inner_left]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    simpa only [← mat_inner,real_inner_comm x] using axis_smaller d r₁ (x ⊗ₜ[ℝ] b₀ i)
  simp only [Function.comp_apply,← b₀.sum_sq_inner_left,mat_inner]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => axis_smaller d r₁ (b₀ i ⊗ₜ[ℝ] x)

end

/-! A quantitative spectral cut retains the correlation with the original list. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {r₁ : Finset ι} {y : A₀ → E} {θ : ℝ}

theorem axis_gain (d : Diagonal f (mat (raw y)) l) (hi : ∀ i ∈ r₁, θ < l i)
    (tp : 0 < θ) (low : 2*‖raw y‖^2 ≤ θ*(∑ i, ‖y i‖^2)) :
    ∑ i, ‖y i‖^2 ≤ 2*(∑ i, ⟪y i,(axis f r₁)ᗮ.starProjection (y i)⟫) := by
  let H := axis f r₁
  have p : 2*(∑ i, ‖H.starProjection (y i)‖^2) ≤ ∑ i, ‖y i‖^2 := by
    apply le_of_mul_le_mul_left _ tp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (axis_cost d hi tp.le) (by norm_num : (0:ℝ) ≤ 2)).trans low
  have e (x : E) : ⟪x,Hᗮ.starProjection x⟫ = ‖x‖^2-‖H.starProjection x‖^2 := by
    rw [starProjection_orthogonal_val,inner_sub_right,real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq (H.starProjection x),inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr (proj_mem _ _)]
  change _ ≤ 2*(∑ i, ⟪y i,Hᗮ.starProjection (y i)⟫)
  simp_rw [e,sum_sub_distrib]
  linarith only [p]

theorem cut_position {g : ℝ} (tp : 0 < θ) (gp : 0 < g)
    (d : Diagonal f (mat (raw y)) l) (en : ∑ i, ‖y i‖^2 ≤ 1)
    (q : θ+(Fintype.card ι:ℝ)*g ≤ a) :
    ∃ r₁, Separated r₁ l g ∧ (∀ i ∈ r₁, θ < l i) ∧ (∀ i ∉ r₁, l i ≤ a) := by
  have nn (i : ι) : 0 ≤ l i := by
    rw [← diag_entry d,raw_energy]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have tr : ∑ i, l i ≤ 1 := by
    rw [← axis_trace d]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_starProjection_apply_le _ _) _).trans en
  obtain ⟨n,hn⟩ := exists_nat_gt θ⁻¹
  have pay : 1 ≤ (n:ℝ)*θ := by
    rw [← div_le_iff₀ tp,one_div]
    exact hn.le
  obtain ⟨u,_,sep,hi,lo⟩ := cut_positive gp tp pay nn tr
  exact ⟨u,sep,hi,fun i h => (lo i h).trans q⟩

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassTravel -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Identifying a listed covariance with the one-input marginal. -/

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

def singleTail (tag : Ω) (D₀ : Type) : ({i // i ≠ tag} → D₀) ≃ (Vacant {tag} → D₀) where
  toFun g i := g ⟨i.val,by simpa using i.property⟩
  invFun g i := g ⟨i.val,by simpa using i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.reframed (h : Listed tag b₀ u L z) (g : {i // i ≠ tag} → D₀) :
    reframe (Sketch.splitAt tag D₀) b₀ u g = z (L (singleTail tag D₀ g)) := by
  have he (i) : loneChart tag D₀ ((Sketch.splitAt tag D₀).symm (i,g)) =
      (i,singleTail tag D₀ g) := by
    have hd (x) : loneChart tag D₀ x =
        ((Sketch.splitAt tag D₀ x).1,singleTail tag D₀ (Sketch.splitAt tag D₀ x).2) := rfl
    rw [hd,Equiv.apply_symm_apply]
  apply mat_injective
  ext v
  rw [← b₀.sum_repr' v]
  simp only [map_sum,map_smul,reframe,pack_at,h _,he]

def frontSlot (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {T | ∀ y, mat T y ∈ P}
  zero_mem' y := by simp
  add_mem' {x y} a b w := by rw [map_add,add_apply];exact P.add_mem (a w) (b w)
  smul_mem' r x a w := by rw [map_smul,smul_apply];exact P.smul_mem _ (a w)

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.support (h : Listed tag b₀ u L z) (hs : ∀ i, u i ∈ P) (j : A₀) :
    z j ∈ frontSlot P E := by
  obtain ⟨g,rfl⟩ := ((singleTail tag D₀).trans L).surjective j
  rw [Equiv.trans_apply,← h.reframed g]
  intro x
  rw [← b₀.sum_repr' x,map_sum]
  refine P.sum_mem fun i _ => ?_
  rw [map_smul,reframe,pack_at]
  exact P.smul_mem _ (hs _)

variable [DecidableEq D₀] {D : Finset (Rot E)}

theorem Listed.fixed (h : Listed tag b₀ u L z) (mov : Steady D b₀ u δ)
    (en : ∑ j, ‖u j‖^2 ≤ 1) :
    Fixed D (fun U => congrIsometry U U) (mat (raw z)) δ := by
  have q := (mov.pairs tag).comm ((reframe_total (Sketch.splitAt tag D₀) b₀ u).le.trans en)
  have hv : raw (reframe (Sketch.splitAt tag D₀) b₀ u) = raw z := by
    unfold raw
    rw [← ((singleTail tag D₀).trans L).sum_comp]
    simp only [Equiv.trans_apply,h.reframed]
  rwa [hv] at q

end

/-! The motion from a spectral cut on one pair of slots. -/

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

theorem comm_complement (Q : Submodule ℝ E) (V : Rot E) :
    commError Qᗮ.starProjection V = commError Q.starProjection V := by
  rw [commError,commError,Q.starProjection_orthogonal',sub_mul,one_mul,mul_sub,mul_one]
  rw [show (op V-Q.starProjection*op V)-(op V-op V*Q.starProjection) =
    -(Q.starProjection*op V-op V*Q.starProjection) by abel,norm_neg]

variable [DecidableEq D₀] {D : Finset (Rot E)} {H : Submodule ℝ (E ⊗[ℝ] E)}
    {v : (Ω → D₀) → E}

omit [Fintype A₀] in
theorem Listed.trim (h : Listed tag b₀ u L z) (hv : Listed tag b₀ v L (Hᗮ.starProjection ∘ z))
    (mov : Steady D b₀ u δ) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (fix : Fixed D (fun U => congrIsometry U U) H.starProjection ε) :
    Steady D b₀ v (δ+2*ε) := by
  have r : reframe (Sketch.splitAt tag D₀) b₀ v =
      Hᗮ.starProjection ∘ reframe (Sketch.splitAt tag D₀) b₀ u := by
    funext g
    rw [hv.reframed,Function.comp_apply,Function.comp_apply,h.reframed]
  let c := rowBasis {l // l ≠ tag} D₀
  have p : ‖pack c (reframe (Sketch.splitAt tag D₀) b₀ u)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,pack_norm,reframe_total]
    exact en
  intro V hV
  have m : motion b₀ v V ≤ motion b₀ u V + ε := by
    rw [motion_regroup b₀ v V tag c,motion_regroup b₀ u V tag c,slice,r,first_packed,slice]
    refine (front_error _ Hᗮ.starProjection_norm_le _ _ _ _).trans (add_le_add le_rfl ?_)
    rw [comm_complement]
    exact (mul_le_of_le_one_right (commError_nonneg _ _) p).trans (fix _ hV)
  linarith only [m,mov V hV]

end

/-! Trimming a listed tensor without losing support, motion or the correlation. -/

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

variable [DecidableEq D₀] {D : Finset (Rot E)} {θ γ : ℝ}

theorem Listed.spectral (g : Listed tag b₀ u L z) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u δ) (en : ∑ j, ‖u j‖^2 ≤ 1) (flat : SliceFlat z a)
    (tp : 0 < θ) (gp : 0 < γ) (q : θ+(finrank ℝ E:ℝ)^2*γ ≤ a)
    (low : 2*‖raw z‖^2 ≤ θ*(∑ j, ‖z j‖^2)) :
    ∃ (v : (Ω → D₀) → E) (y : A₀ → E ⊗[ℝ] E),
      Listed tag b₀ v L y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (δ+2*((finrank ℝ E:ℝ)^4*(γ⁻¹*δ))) ∧ TripleFlat y a ∧
      ∑ j, ‖z j‖^2 ≤ 2*(∑ j, ⟪z j,y j⟫) := by
  have e := g.energy.ge.trans en
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  obtain ⟨s,sep,hi,lo⟩ := cut_position tp gp d e (dim.symm ▸ q :
    θ+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*γ ≤ a)
  let H := axis f s
  let y := Hᗮ.starProjection ∘ z
  let v (j : Ω → D₀) := mat (y (L ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L y := fun _ => rfl
  have ap : 0 ≤ a := le_trans (by positivity) q
  refine ⟨v,y,hv,?_,?_,g.trim hv mov en ?_,
    ⟨flat.trim d b₀ s,ap,axis_frame d lo ap⟩,axis_gain d hi tp low⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => tp.trans (hi _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (z i)) 2).trans e
  intro V hV
  have b := d.cut (X:=op (congrIsometry V V)) sep gp (g.fixed mov en V hV)
  rw [dim,← pow_mul] at b
  exact b

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassSlots -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The Hilbert–Schmidt norm of the weight Gram matrix controls every mixture. -/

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

def GramCost (c : B₀ → A₀ → ℝ) (a : ℝ) : Prop :=
  (∑ i, ∑ k, (∑ j, c j i*c j k)^2) ≤ a^2

omit [FiniteDimensional ℝ E] in
theorem GramCost.vectors {c : B₀ → A₀ → ℝ} (h : GramCost c a)
    (p : 0 ≤ a) {x : A₀ → E} {y : B₀ → E}
    (e : ∀ j, y j = ∑ i, c j i • x i) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  let f := fun v : A₀ × A₀ => ∑ j, c j v.1*c j v.2
  let g := fun v : A₀ × A₀ => ⟪x v.1,x v.2⟫
  have v : ∑ j, ‖y j‖^2 = ∑ u, f u*g u := by
    rw [Fintype.sum_prod_type]
    simp only [f,g,sum_mul]
    simp_rw [show ∀ i, (∑ k, ∑ j, c j i*c j k*⟪x i,x k⟫) =
        ∑ j, ∑ k, c j i*c j k*⟪x i,x k⟫ from fun _ => sum_comm]
    rw [sum_comm (f:=fun i j => ∑ k, c j i * c j k * ⟪x i,x k⟫)]
    refine sum_congr rfl fun j _ => ?_
    rw [e,← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [real_inner_comm (x i) (x k)]; ring
  have u : ∑ z, f z^2 ≤ a^2 := by rw [Fintype.sum_prod_type]; exact h
  have w : ∑ z, g z^2 ≤ (∑ i, ‖x i‖^2)^2 := by
    rw [Fintype.sum_prod_type,sq (∑ i, ‖x i‖^2),sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => sq_inner_bound _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [v,mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans (mul_le_mul u w (by positivity) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem GramCost.combine {c : B₀ → A₀ → ℝ} (h : GramCost c a)
    (p : 0 ≤ a) {x : A₀ × C₀ → E} {y : B₀ × C₀ → E}
    (e : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  exact sum_le_sum fun k _ => h.vectors (x:=fun i => x (i,k)) (y:=fun j => y (j,k)) p
    (fun j => e j k)

end

/-! Each single-slot marginal gains a square root of the original purity. -/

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

theorem TwoIndex.gram (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    GramCost (columns o b₀ u) (‖raw (groupedRows (h.source b₀ u))‖) := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ l, columns o b₀ u l r * columns o b₀ u l s := by
    trans ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫
    · simp only [groupedRows, PiLp.inner_apply, TwoIndex.source, pack_inner]
      rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
      rfl
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [columns]
    rw [← b₀.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (u ((splitSet o D₀).symm (a,s))) (b₀ k)]
  unfold GramCost
  rw [raw_gram,sum_comm]
  exact le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [he])

theorem TwoIndex.slots_tight (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (bound : SliceFlat (h.source b₀ u) a) :
    SliceFlat (h.combo b₀ u) (‖raw (groupedRows (h.source b₀ u))‖*a) := by
  have v := h.gram b₀ u
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [mul_assoc]
    refine le_trans (v.combine (x:=fun i => adjoint (mat (h.source b₀ u i)) x)
      (y:=fun j => adjoint (mat (h.combo b₀ u j)) x) (norm_nonneg _) ?_)
      (mul_le_mul_of_nonneg_left (bound.left x) (norm_nonneg _))
    intro j k
    simp [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply]
  rw [mul_assoc]
  refine le_trans (v.combine (x:=fun i => mat (h.source b₀ u i) x)
    (y:=fun j => mat (h.combo b₀ u j) x) (norm_nonneg _) ?_)
    (mul_le_mul_of_nonneg_left (bound.right x) (norm_nonneg _))
  intro j k
  simp only [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

/-! Retain cubic mass when an orthogonal projection keeps at least half the energy. -/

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

theorem weighted_pair {x : A₀ → E} {c : B₀ → A₀ → ℝ} {z y : B₀ → E}
    (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, z j = ∑ i, c j i • x i) :
    (∑ j, ⟪z j,y j⟫)^2 ≤ ‖raw x‖*‖raw y‖ := by
  have eq : ∑ j, ⟪z j,y j⟫ = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact real_inner_le_norm (raw x) (raw y)

theorem Mixing.recover {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z y : B₀ × C₀ → E}
    (h : Mixing x c z) (balance : ‖raw (groupedRows x)‖^2 ≤ a)
    (gain : a ≤ 2*(∑ p, ⟪z p,y p⟫)) (pos : 0 < a) :
    a^3 ≤ 16*(Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  have e : ∀ j, groupedRows z j = ∑ i, c j i • groupedRows x i := by
    intro j
    ext k
    rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  have eq : (∑ j, ⟪groupedRows z j,groupedRows y j⟫) = ∑ p, ⟪z p,y p⟫ := by
    rw [Fintype.sum_prod_type]
    simp only [groupedRows,PiLp.inner_apply]
  have w := weighted_pair (y:=groupedRows y) h.weights e
  rw [eq] at w
  have m := (pow_le_pow_left₀ pos.le gain 2)
  rw [mul_pow] at m
  have m' := m.trans (mul_le_mul_of_nonneg_left w (sq_nonneg 2))
  apply le_of_mul_le_mul_left _ pos
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (2^2*(‖raw (groupedRows x)‖*‖raw (groupedRows y)‖))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) m' 2
    _ = 16*(‖raw (groupedRows x)‖^2*‖raw (groupedRows y)‖^2) := by ring
    _ ≤ 16*(a*((Fintype.card C₀:ℝ)*‖raw y‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul balance (trace_loss y) (sq_nonneg _) pos.le) (by norm_num)
    _ = _ := by ring

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassFrame -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A gap for the spectral projection and its motion allowance. -/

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

variable {τ d : ℝ}

theorem mass_margin (dp : 0 < d) (dim : d ≤ τ)
    (q : 1 ≤ b*τ) :
    2*b/d + d^2*(τ^4)⁻¹ ≤ b*(3/d) := by
  have tp := dp.trans_le dim
  have a : d^3 ≤ b*τ^4 := calc
    _ ≤ τ^3 := pow_le_pow_left₀ dp.le dim _
    _ ≤ b*τ*τ^3 := le_mul_of_one_le_left (by positivity) q
    _ = _ := by ring
  have x : d^2*(τ^4)⁻¹ ≤ b/d := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) dp,← pow_succ]
    exact a
  linarith only [x,show 2*b/d+b/d=b*(3/d) by ring]

theorem mass_motion (h : 80000 ≤ τ) (dp : 0 < d) (dim : d ≤ τ) (nn : 0 ≤ δ) :
    40*δ+2*(d^4*(((τ^4)⁻¹)⁻¹*(40*δ))) ≤ τ^20*δ := by
  have tp : 1 ≤ τ := by linarith
  rw [inv_inv]
  refine le_trans (b:=40*δ+2*(τ^4*(τ^4*(40*δ)))) (by gcongr) ?_
  rw [show 40*δ+2*(τ^4*(τ^4*(40*δ))) = (40+80*τ^8)*δ by ring]
  refine mul_le_mul_of_nonneg_right ?_ nn
  have p := one_le_pow₀ tp (n:=8)
  calc
    _ ≤ τ*τ^8 := by nlinarith only [p,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ τ^8)]
    _ ≤ τ^20 := by rw [← pow_succ'];exact pow_le_pow_right₀ tp (by decide)

theorem mass_high (dp : 0 < d) (bp : 0 < b) (eq : b^2 = a) (u : a ≤ 1)
    (low : d*μ ≤ a^2) : 2*μ ≤ 2*b/d*a := by
  have v : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (u.trans_eq (by norm_num))) zero_le_one
  have ab : a ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le v
  have p := (sq_nonneg b).trans_eq eq
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  nlinarith only [low,mul_le_mul_of_nonneg_right ab p]

end

/-! Bound a matrix by applying the squared Gram estimate once more. -/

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

def pairWeight (w : B₀ → A₀ → ℝ) (j k : B₀) := ∑ i, w j i * w k i

def TwiceBound (w : B₀ → A₀ → ℝ) (b : ℝ) : Prop :=
  GramCost (pairWeight w) (b^2)

omit [FiniteDimensional ℝ E] in
theorem frame_pair (w : B₀ → A₀ → ℝ) (x : A₀ → E) (y : B₀ → E) :
    (∑ j, ⟪y j, ∑ i, w j i • x i⟫) =
      ∑ i, ⟪x i, ∑ j, w j i • y j⟫ := by
  simp only [inner_sum, real_inner_smul_right]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm]

omit [FiniteDimensional ℝ E] in
theorem frame_twice (w : B₀ → A₀ → ℝ) (y : B₀ → E) (j : B₀) :
    (∑ i, w j i • ∑ k, w k i • y k) = ∑ k, pairWeight w j k • y k := by
  simp only [pairWeight, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [sum_comm]

omit [FiniteDimensional ℝ E] in
theorem frame_young (b : ℝ) (x y : A₀ → E) :
    2*b*(∑ i, ⟪x i,y i⟫) ≤ b^2*(∑ i, ‖x i‖^2) + ∑ i, ‖y i‖^2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := sq_nonneg ‖b • x i - y i‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] in
theorem TwiceBound.vectors {w : B₀ → A₀ → ℝ} (h : TwiceBound w b)
    (p : 0 < b) {x : A₀ → E} {y : B₀ → E}
    (e : ∀ j, y j = ∑ i, w j i • x i) :
    ∑ j, ‖y j‖^2 ≤ b*(∑ i, ‖x i‖^2) := by
  let v := fun i => ∑ j, w j i • y j
  let q := fun j => ∑ i, w j i • v i
  have vk : ∑ i, ‖v i‖^2 ≤ b*(∑ j, ‖y j‖^2) := by
    have est := GramCost.vectors (c:=pairWeight w) (a:=b^2) h (sq_nonneg b)
      (x:=y) (y:=q) (frame_twice w y)
    have r : (∑ j, ⟪y j,q j⟫) = ∑ i, ‖v i‖^2 := by
      rw [show (∑ j, ⟪y j,q j⟫) = ∑ i, ⟪v i,v i⟫ from frame_pair w v y]
      simp only [real_inner_self_eq_norm_sq]
    have f := frame_young b y q
    rw [r] at f
    apply le_of_mul_le_mul_left _ p
    nlinarith only [f,est]
  have r : (∑ i, ⟪x i,v i⟫) = ∑ j, ‖y j‖^2 := by
    rw [show (∑ i, ⟪x i,v i⟫) = ∑ j, ⟪y j,∑ i, w j i • x i⟫ from (frame_pair w x y).symm]
    simp only [← e, real_inner_self_eq_norm_sq]
  have f := frame_young b x v
  rw [r] at f
  apply le_of_mul_le_mul_left _ p
  nlinarith only [f,vk]

omit [FiniteDimensional ℝ E] in
theorem TwiceBound.combine {c : B₀ → A₀ → ℝ} (h : TwiceBound c a)
    (p : 0 < a) {x : A₀ × C₀ → E} {y : B₀ × C₀ → E}
    (e : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ a*(∑ i, ‖x i‖^2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  exact sum_le_sum fun k _ => h.vectors (x:=fun i => x (i,k)) (y:=fun j => y (j,k)) p
    (fun j => e j k)

end

/-! Apply the estimate to the grouped rows of the first contraction. -/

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

theorem twiceBound_of_gram {w : B₀ → A₀ → ℝ} {x : A₀ → E} {y : B₀ → E}
    (h : ∀ i l, ⟪x i,x l⟫ = ∑ k, w k i*w k l)
    (e : ∀ j, y j = ∑ i, w j i • x i) (cost : ‖raw y‖ ≤ b^2) :
    TwiceBound w b := by
  have eq (j s : B₀) : ⟪y j,y s⟫ = ∑ k, pairWeight w k j * pairWeight w k s := by
    rw [e, e]
    simp only [sum_inner, real_inner_smul_left]
    simp only [inner_sum, real_inner_smul_right, h, mul_sum]
    simp_rw [show ∀ i, (∑ l, ∑ k, w j i * (w s l * (w k i * w k l))) =
      ∑ k, ∑ l, w j i * (w s l * (w k i * w k l)) from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [pairWeight,pairWeight,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  unfold TwiceBound GramCost
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) cost 2)
  rw [raw_gram,sum_comm]
  exact le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [eq])

omit [FiniteDimensional ℝ E] in
theorem Mixing.grouped {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z : B₀ × C₀ → E}
    (h : Mixing x c z) :
    ∀ j, groupedRows z j = ∑ i, c j i • groupedRows x i := by
  intro j
  ext k
  rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
  exact h.formula j k

theorem TwoIndex.pair_gram (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ j, ‖u j‖^2 ≤ 1)
    (cost : ‖raw (groupedRows (h.combo b₀ u))‖ ≤ b^2) :
    TwiceBound (columns o b₀ u) b := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ l, columns o b₀ u l r * columns o b₀ u l s := by
    trans ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫
    · simp only [groupedRows, PiLp.inner_apply, TwoIndex.source, pack_inner]
      rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
      rfl
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [columns]
    rw [← b₀.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (u ((splitSet o D₀).symm (a,s))) (b₀ k)]
  exact twiceBound_of_gram he (h.mixing b₀ en).grouped cost

theorem TwoIndex.slots_twice (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (bp : 0 < b) (cost : ‖raw (groupedRows (h.combo b₀ u))‖ ≤ b^2)
    (en : ∑ j, ‖u j‖^2 ≤ 1) (bound : SliceFlat (h.source b₀ u) a) :
    SliceFlat (h.combo b₀ u) (b*a) := by
  have v := h.pair_gram b₀ en cost
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [mul_assoc]
    refine le_trans (v.combine (x:=fun i => adjoint (mat (h.source b₀ u i)) x)
      (y:=fun j => adjoint (mat (h.combo b₀ u j)) x) bp ?_)
      (mul_le_mul_of_nonneg_left (bound.left x) bp.le)
    intro j k
    simp [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply]
  rw [mul_assoc]
  refine le_trans (v.combine (x:=fun i => mat (h.source b₀ u i) x)
    (y:=fun j => mat (h.combo b₀ u j) x) bp ?_)
    (mul_le_mul_of_nonneg_left (bound.right x) bp.le)
  intro j k
  simp only [TwoIndex.combo,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassDiscard -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Control the fourth moment after grouping, by orthogonality of the discarded part. -/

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

theorem split_inner (H₀ : Submodule ℝ E) (x y : E) :
    ⟪x,y⟫ = ⟪H₀ᗮ.starProjection x,H₀ᗮ.starProjection y⟫ +
      ⟪H₀.starProjection x,H₀.starProjection y⟫ := by
  rw [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (proj_mem _ _),
    inner_starProjection_left_eq_right (K:=H₀),
    starProjection_eq_self_iff.mpr (proj_mem _ _),
    starProjection_orthogonal_val, inner_sub_right, sub_add_cancel]

omit [Fintype B₀] in
theorem grouped_split (H₀ : Submodule ℝ E) (z : B₀ × C₀ → E) (i j : B₀) :
    ⟪groupedRows z j,groupedRows z i⟫ =
      ⟪groupedRows (H₀ᗮ.starProjection ∘ z) j,groupedRows (H₀ᗮ.starProjection ∘ z) i⟫ +
      ⟪groupedRows (H₀.starProjection ∘ z) j,groupedRows (H₀.starProjection ∘ z) i⟫ := by
  simp only [groupedRows, PiLp.inner_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => split_inner _ _ _

theorem grouped_cost (z : B₀ × C₀ → E) :
    ‖raw (groupedRows z)‖^2 ≤ (∑ j, ‖z j‖^2)^2 := by
  have e : ∑ i, ‖groupedRows z i‖^2 = ∑ j, ‖z j‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [← real_inner_self_eq_norm_sq,groupedRows,PiLp.inner_apply]
  rw [raw_gram,← e,sq (∑ i, ‖groupedRows z i‖^2),sum_mul_sum,sum_comm]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sq_inner_bound _ _

theorem grouped_trim (H₀ : Submodule ℝ E) (z : B₀ × C₀ → E) :
    ‖raw (groupedRows z)‖^2 ≤
      2*((Fintype.card C₀:ℝ)*‖raw (H₀ᗮ.starProjection ∘ z)‖^2) +
      2*(∑ j, ‖H₀.starProjection (z j)‖^2)^2 := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (trace_loss (H₀ᗮ.starProjection ∘ z)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (grouped_cost (H₀.starProjection ∘ z)) (by norm_num)))
  change _ ≤ 2*‖raw (groupedRows (H₀ᗮ.starProjection ∘ z))‖^2 +
    2*‖raw (groupedRows (H₀.starProjection ∘ z))‖^2
  simp only [raw_gram, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [grouped_split H₀ z]
  exact (show ∀ r s : ℝ, (r+s)^2 ≤ 2*r^2 + 2*s^2 from
    fun r s => by nlinarith only [sq_nonneg (r-s)]) _ _

end

/-! Compare two high spectral subspaces through the energy left after the second projection. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {r₁ r₂ : Finset ι} {y : A₀ → E}

theorem low_diagonal (d : Diagonal f (mat (raw y)) l) {i : ι} (h : i ∉ r₂) :
    l i ≤ ‖mat (raw ((axis f r₂)ᗮ.starProjection ∘ y)) (f i)‖ := by
  classical
  have e : (axis f r₂)ᗮ.starProjection (f i) = f i := by
    rw [starProjection_orthogonal_val,axis_proj,ite_eq_right h,zero_smul,sub_zero]
  have v := real_inner_le_norm (mat (raw ((axis f r₂)ᗮ.starProjection ∘ y)) (f i)) (f i)
  rw [raw_energy,f.orthonormal.norm_eq_one,mul_one] at v
  refine le_trans ?_ v
  rw [← diag_entry d,raw_energy]
  simp only [Function.comp_apply,inner_starProjection_left_eq_right,e,le_refl]

theorem axis_step (d : Diagonal f (mat (raw y)) l)
    (high : ∀ i ∈ r₁, a < l i) (p : 0 ≤ a) (r₂ : Finset ι) :
    a*(∑ j, ‖(axis f r₁).starProjection (y j)‖^2) ≤
      a*(∑ j, ‖(axis f r₂).starProjection (y j)‖^2) +
      ‖raw ((axis f r₂)ᗮ.starProjection ∘ y)‖^2 := by
  classical
  rw [axis_trace d,axis_trace d,pair_norm f]
  have e (r : Finset ι) : ∑ i ∈ r, l i = ∑ i, if i ∈ r then l i else 0 := by
    rw [← sum_filter]
    simp
  rw [e r₁,e r₂,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have nn : 0 ≤ l i := by rw [← diag_entry d,raw_energy]; positivity
  by_cases h : i ∈ r₁
  · rw [ite_eq_left h]
    by_cases u : i ∈ r₂
    · rw [ite_eq_left u]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [ite_eq_right u,mul_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right (high i h).le nn).trans
      ((sq (l i)).ge.trans (pow_le_pow_left₀ nn (low_diagonal d u) 2))
  rw [ite_eq_right h,mul_zero]
  exact add_nonneg (mul_nonneg p (ite_nonneg nn le_rfl)) (sq_nonneg _)

end

/-! Sum the mass of the discarded spectral bands over a geometric sequence of thresholds. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : A₀ → E} {r₀ d : ℝ}

theorem dyadic_tail (diag : Diagonal f (mat (raw y)) l)
    (bp : 0 < b) (dp : 0 < d) (rp : 0 < r₀)
    (small : 16*d*‖raw y‖^2 ≤ r₀)
    (upper : ∀ w : ℝ, b ≤ w → w ≤ 2 → ∃ r₂ : Finset ι,
      (∀ i ∈ r₂, 2*w/d < l i) ∧ 16*d*‖raw ((axis f r₂)ᗮ.starProjection ∘ y)‖^2 ≤ r₀*w^2)
    (n : ℕ) {c : ℝ} (lo : b ≤ c) (hi : c ≤ 2) (top : 1 ≤ 2^n*c)
    (r₁ : Finset ι) (high : ∀ i ∈ r₁, 2*c/d < l i) :
    8*(∑ j, ‖(axis f r₁).starProjection (y j)‖^2) ≤ r₀*(3-c) := by
  have first {w : ℝ} (p : 1 ≤ w) (q : w ≤ 2) (r : Finset ι)
      (hr : ∀ i ∈ r, 2*w/d < l i) :
      8*(∑ j, ‖(axis f r).starProjection (y j)‖^2) ≤ r₀*(3-w) := by
    have v := axis_cost diag hr (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ dp] at v
    have h := mul_le_mul_of_nonneg_right p
      (by positivity : 0 ≤ ∑ j, ‖(axis f r).starProjection (y j)‖^2)
    nlinarith only [v,small,h,rp,mul_le_mul_of_nonneg_left q rp.le]
  induction n generalizing c r₁ with
  | zero =>
    rw [pow_zero,one_mul] at top
    exact first top hi r₁ high
  | succ n ih =>
    by_cases p : 1 ≤ c
    · exact first p hi r₁ high
    have cp := bp.trans_le lo
    have l₀ : b ≤ 2*c := by linarith
    have h₀ : 2*c ≤ 2 := by linarith
    obtain ⟨s,h,j⟩ := upper (2*c) l₀ h₀
    rw [pow_succ,mul_assoc] at top
    have i := ih l₀ h₀ top s h
    have k := axis_step diag high (by positivity) s
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at k
    have v := mul_le_mul_of_nonneg_left k dp.le
    rw [mul_add,mul_div_cancel₀ _ dp.ne',mul_div_cancel₀ _ dp.ne'] at v
    apply le_of_mul_le_mul_left _ cp
    nlinarith only [v,j,mul_le_mul_of_nonneg_left i cp.le]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassScale -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The paired rows record at least the cube of the original purity. -/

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

theorem Mixing.moment {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {z : B₀ × C₀ → E}
    (h : Mixing x c z) (balance : ‖raw (groupedRows x)‖^2 ≤ a)
    (en : ∑ i, ‖z i‖^2 = a) (pos : 0 < a) :
    a^3 ≤ ‖raw (groupedRows z)‖^2 := by
  have eq : (∑ j, ⟪groupedRows z j,groupedRows z j⟫) = a := by
    rw [← en,Fintype.sum_prod_type]
    simp only [groupedRows,PiLp.inner_apply,real_inner_self_eq_norm_sq]
  have w := weighted_pair (y:=groupedRows z) h.weights h.grouped
  rw [eq] at w
  apply le_of_mul_le_mul_left _ pos
  calc
    a*a^3 = (a^2)^2 := by ring
    _ ≤ (‖raw (groupedRows x)‖*‖raw (groupedRows z)‖)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) w 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right balance (sq_nonneg _)

theorem trim_lower {r₀ d m l : ℝ} (p : 0 < r₀) (hn : 0 ≤ l)
    (loss : 8*l ≤ r₀*(3-b)) (bp : 0 < b)
    (split : r₀^2 ≤ 2*(d*m) + 2*l^2) : r₀^2 ≤ 16*d*m := by
  have h : 8*l ≤ 3*r₀ := by nlinarith only [loss,mul_pos p bp]
  nlinarith only [split,pow_le_pow_left₀ (by positivity : 0 ≤ 8*l) h 2,sq_nonneg r₀]

end

/-! A separated low spectral subspace with simultaneous energy and marginal bounds. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : B₀ × C₀ → E} {r₀ d γ : ℝ}

theorem axis_some (diag : Diagonal f (mat (raw y)) l)
    (en : ∑ j, ‖y j‖^2 ≤ 1) (cost : ‖raw (groupedRows y)‖ = r₀)
    (dp : 0 < d) (card : (Fintype.card C₀:ℝ) = d) (rp : 0 < r₀)
    (bp : 0 < b) (eq : b^2 = r₀) (bs : b ≤ 1)
    (gp : 0 < γ) (margin : ∀ w : ℝ, b ≤ w → 2*w/d+(Fintype.card ι:ℝ)*γ ≤ w*(3/d))
    (small : 16*d*‖raw y‖^2 ≤ r₀) :
    ∃ (w : ℝ) (s : Finset ι), b ≤ w ∧ Separated s l γ ∧
      (∀ i ∈ s, 2*w/d < l i) ∧ (∀ i ∉ s, l i ≤ w*(3/d)) ∧
      r₀*w^2 ≤ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  by_contra bad
  have below (w : ℝ) (h : b ≤ w) : ∃ s : Finset ι,
      (∀ i ∈ s, 2*w/d < l i) ∧ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 < r₀*w^2 := by
    have wp := bp.trans_le h
    obtain ⟨s,sep,hi,lo⟩ := cut_position (by positivity) gp diag en (margin w h)
    exact ⟨s,hi,lt_of_not_ge fun q => bad ⟨w,s,h,sep,hi,lo,q⟩⟩
  obtain ⟨s,hi,lt⟩ := below b le_rfl
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (1/b) (by norm_num : (1:ℝ) < 2)
  have top := ((div_lt_iff₀ bp).mp h).le
  have lim := dyadic_tail diag bp dp rp small (fun w hw _ => by
    obtain ⟨r,z,m⟩ := below w hw
    exact ⟨r,z,m.le⟩) n le_rfl (by linarith) top s hi
  have p := grouped_trim (axis f s) y
  rw [cost,card] at p
  rw [eq,← sq] at lt
  exact lt.not_ge (trim_lower rp (by positivity) lim bp p)

end

/-! Choose a spectral threshold across all scales down to the square root of the grouped moment. -/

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

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem Listed.band {L₀ : (Vacant {tag} → D₀) ≃ (B₀ × D₀)}
    {x : B₀ × D₀ → E ⊗[ℝ] E}
    (g : Listed tag b₀ u L₀ x) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : ∀ b : ℝ, 0 < b → ‖raw (groupedRows x)‖ ≤ b^2 →
      SliceFlat x (b*(3/(finrank ℝ E:ℝ))))
    (across : TripleFlat x (3/(finrank ℝ E:ℝ))) (ep : 0 < η)
    (high : η^2 ≤ a)
    (moment : a^3 ≤ ‖raw (groupedRows x)‖^2)
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (q : 1 ≤ η^3*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (B₀ × D₀) → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L₀ y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      a^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      η^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  let r₀ := ‖raw (groupedRows x)‖
  let b := √r₀
  have e := g.energy.ge.trans en
  have rp : η^3 ≤ r₀ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← pow_mul, Nat.mul_comm 3 2, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) high 3).trans moment
  have rpos := lt_of_lt_of_le (by positivity) rp
  have rs : r₀ ≤ 1 := le_of_sq_le_sq ((grouped_cost x).trans
    (pow_le_pow_left₀ (by positivity) e 2)) zero_le_one
  have eq : b^2 = r₀ := Real.sq_sqrt rpos.le
  have bp : 0 < b := Real.sqrt_pos_of_pos rpos
  have bs : b ≤ 1 := le_of_sq_le_sq (eq.le.trans (rs.trans_eq (by norm_num))) zero_le_one
  rcases le_total r₀ (16*(finrank ℝ E:ℝ)*‖raw x‖^2) with hi|lo
  · have tp : 1 ≤ τ := by linarith
    refine ⟨u,x,1,g,supp,en,mov.relax (mul_le_mul_of_nonneg_right
      ((by linarith : 40 ≤ τ).trans (le_self_pow₀ tp (by decide))) nn),by simpa using across,?_,?_⟩
    · exact moment.trans (((sq r₀).le.trans (mul_le_of_le_one_right rpos.le rs)).trans hi)
    simpa using rp.trans hi
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim₀ : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  have margin (w : ℝ) (hw : b ≤ w) :
      2*w/(finrank ℝ E:ℝ)+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*(τ^4)⁻¹ ≤
      w*(3/(finrank ℝ E:ℝ)) := by
    rw [dim₀]
    have rb : r₀ ≤ b := by rw [← eq,sq];exact mul_le_of_le_one_right bp.le bs
    exact mass_margin dp dim (q.trans (mul_le_mul_of_nonneg_right
      (rp.trans (rb.trans hw)) (dp.le.trans dim)))
  obtain ⟨w,s,hw,sep,hi₀,lo₀,pay⟩ := axis_some d e (r₀:=r₀) rfl dp
    (by rw [Module.finrank_eq_card_basis b₀.toBasis]) rpos bp eq bs (by positivity) margin lo
  have wp := bp.trans_le hw
  have kw : r₀ ≤ w^2 := eq.ge.trans (pow_le_pow_left₀ bp.le hw _)
  let H := axis f s
  let y := Hᗮ.starProjection ∘ x
  let v (j : Ω → D₀) := mat (y (L₀ ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L₀ y := fun _ => rfl
  have ap : 0 ≤ w*(3/(finrank ℝ E:ℝ)) := by positivity
  refine ⟨v,y,w,hv,?_,?_,(g.trim hv mov en ?_).relax (mass_motion h dp dim nn),
    ⟨(flat w wp kw).trim d b₀ s,ap,axis_frame d lo₀ ap⟩,?_,?_⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => lt_trans (by positivity) (hi₀ _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (x i)) 2).trans e
  · intro V hV
    have t₀ := d.cut (X:=op (congrIsometry V V)) sep (by positivity) (g.fixed mov en V hV)
    rw [dim₀,← pow_mul] at t₀
    exact t₀
  · exact moment.trans ((sq r₀).le.trans ((mul_le_mul_of_nonneg_left kw rpos.le).trans pay))
  exact (mul_le_mul_of_nonneg_right rp (sq_nonneg w)).trans pay

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassFinal -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Recover both the motion bound and the improved marginal bound from the same contraction. -/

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

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem TwoIndex.band (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (ep : 0 < η) (high : η^2 ≤ purity (splitSet o D₀) u)
    (q : 1 ≤ η^3*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Twin o → D₀) → E) (y : ((↥o → D₀) × D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed (leading i) b₀ v (h.rest D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      (purity (splitSet o D₀) u)^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      η^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have mix := h.mixing b₀ en
  have l := h.listed b₀ u
  have a := twin_norm b₀ o u (rowBasis (Twin o) D₀)
  rw [pack_norm] at a
  have m : ∑ f, ‖twinRows b₀ o u f‖^2 ≤ 1 :=
    a.le.trans ((purity_le _ u).trans (pow_le_one₀ (by positivity) en))
  have p : 0 < purity (splitSet o D₀) u := lt_of_lt_of_le (by positivity) high
  refine l.band (twin_support support b₀ o) ((move.twin en o).relax (by linarith)) m
    (fun _ bp cost => h.slots_twice b₀ bp cost en flat)
    (mix.slots (by positivity) flat across) ep high
    (mix.moment (h.retained b₀ u).le (l.energy.symm.trans a) p) big dp dim q nn

end

/-! Allow the two rescaling bounds to use different powers. -/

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

theorem mass_pay_weak {w d m : ℝ} {i j k : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i ≤ a) (nn : 0 ≤ w) (dn : 0 ≤ d) (mn : 0 ≤ m)
    (cost : a^j*w ≤ 16*d*m) (room : i*j < k) :
    w ≤ d*power t k*m := by
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (invPower_pos big i).le high j) nn).trans cost
  rw [invPower_pow,invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  calc
    _ ≤ power t (i*j)*(16*d*m) := v
    _ = d*(16*power t (i*j))*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dn) mn

theorem mass_normalize_band {d m c : ℝ} {i j k h : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (cost : a^3 ≤ 16*d*m) (light : (invPower t h)^3*c^2 ≤ 16*d*m)
    (r : i*3 < k) (s : h*3 < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t k ∧ (e*c)^2 ≤ d*power t j := by
  have p := mass_pay_weak big high.le zero_le_one dp.le mn (by rwa [mul_one]) r
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big k)) p
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mass_pay_weak big le_rfl (sq_nonneg c) dp.le mn light s)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpCross -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A product formula for two Gram matrices of slices. -/

section
open Sketch

variable {U V : Type} [Fintype U] [Fintype V]

def sliceGram (x : U → V → ℝ) (r s : U) : ℝ := ∑ k, x r k * x s k

theorem slice_product (x y : U → V → ℝ) :
    ∑ r, ∑ s, sliceGram x r s * sliceGram y r s =
      ∑ k, ∑ l, (∑ r, x r k * y r l)^2 := by
  rw [← Fintype.sum_prod_type' (fun r s => sliceGram x r s * sliceGram y r s),
    ← Fintype.sum_prod_type' (fun k l => (∑ r, x r k * y r l)^2)]
  unfold sliceGram
  simp only [sq, sum_mul_sum]
  have u (r s : U) : ∑ k, ∑ l, x r k*x s k*(y r l*y s l) =
      ∑ q : V × V, x r q.1*x s q.1*(y r q.2*y s q.2) := by rw [Fintype.sum_prod_type]
  simp_rw [u]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem square_exchange {ι : Type} (S : Finset ι) (g : ι → U → U → ℝ) :
    ∑ i, ∑ j, (∑ e ∈ S, g e i j)^2 = ∑ e ∈ S, ∑ f ∈ S, ∑ i, ∑ j, g e i j*g f i j := by
  rw [← Fintype.sum_prod_type' (fun i j => (∑ e ∈ S, g e i j)^2)]
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpMatrix -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The third marginal controls the product of two Gram matrices. -/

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

variable {x : A₀ × C₀ → E} {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem Across.column_bound (h : Across x a) (ap : 0 ≤ a) (b : A₀ → ℝ) :
    FrameBound (fun k => ∑ i, b i • x (i,k)) ((∑ i, b i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • ∑ i, b i • x (i,k) = ∑ i, b i • ∑ k, f k • x (i,k) := by
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector b (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (h f) (by positivity))

def sliceCoords (x : A₀ × C₀ → E) (v : E) (r : A₀) (k : C₀) : ℝ := ⟪x (r,k),v⟫

variable {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}

theorem Across.product_le (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (u v : ι) :
    ∑ r, ∑ s, sliceGram (sliceCoords x (f u)) r s * sliceGram (sliceCoords x (f v)) r s ≤
    l u * a := by
  rw [slice_product,← diag_entry diag,raw_energy,Fintype.sum_prod_type,sum_comm (f:=fun r k => ⟪x (r,k),f u⟫^2),sum_mul]
  refine sum_le_sum fun k _ => ?_
  have b := h.column_bound ap (fun i => ⟪x (i,k), f u⟫) (f v)
  simp only [sum_inner,real_inner_smul_left, f.orthonormal.norm_eq_one, one_pow, mul_one] at b
  exact b

theorem Across.both_products (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (u v : ι) :
    ∑ r, ∑ s, sliceGram (sliceCoords x (f u)) r s * sliceGram (sliceCoords x (f v)) r s ≤
    min (l u) (l v) * a := by
  rcases le_total (l u) (l v) with uv|vu
  · rw [min_eq_left uv]; exact h.product_le ap diag u v
  rw [min_eq_right vu]
  refine le_trans (le_of_eq ?_) (h.product_le ap diag v u)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpExpansion -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Resolving the Gram matrix into orthogonal slices. -/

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

variable {x : A₀ × C₀ → E} {ι : Type} [Fintype ι]

theorem projected_pair (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (v w : E) :
    ⟪(axis f s).starProjection v,(axis f s).starProjection w⟫ =
    ∑ i ∈ s, ⟪v,f i⟫ * ⟪w,f i⟫ := by
  have p := axis_energy f s (v+w)
  rw [map_add,norm_add_sq_real,axis_energy,axis_energy] at p
  have h : ∑ i ∈ s, ⟪v+w,f i⟫^2 =
      (∑ i ∈ s, ⟪v,f i⟫^2) + (∑ i ∈ s, ⟪w,f i⟫^2) + 2*∑ i ∈ s, ⟪v,f i⟫ * ⟪w,f i⟫ := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_add_left]
    ring
  linarith only [p,h]

omit [Fintype A₀] in
theorem projected_gram (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (x : A₀ × C₀ → E) (r q : A₀) :
    ⟪groupedRows ((axis f s).starProjection ∘ x) q, groupedRows ((axis f s).starProjection ∘ x) r⟫ =
    ∑ i ∈ s, sliceGram (sliceCoords x (f i)) r q := by
  rw [real_inner_comm]
  simp only [groupedRows,PiLp.inner_apply,Function.comp_apply,projected_pair]
  rw [sum_comm]
  rfl

variable {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}

theorem Across.trimmed_sum (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (s : Finset ι) :
    ‖raw (groupedRows ((axis f s).starProjection ∘ x))‖^2 ≤
      (∑ i ∈ s, ∑ j ∈ s, min (l i) (l j))*a := by
  rw [raw_gram]
  simp_rw [projected_gram]
  rw [square_exchange s (fun i => sliceGram (sliceCoords x (f i))),sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ => h.both_products ap diag i j

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpMass -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A bound on the cumulative mass from the second moment at every threshold. -/

section
open Sketch

variable {ι : Type} {s : Finset ι} {l : ι → ℝ} {z t : ℝ}

theorem cumulative_tail (zp : 0 ≤ z) (tp : 0 ≤ t)
    (pos : ∀ i ∈ s, 0 < l i) (cap : ∀ i ∈ s, l i ≤ t)
    (part : ∀ (r : Finset ι), r ⊆ s → ∀ a : ℝ, 0 < a →
      (∀ i ∈ r, l i ≤ a) → ∑ i ∈ r, (l i)^2 ≤ z*a^2) :
    ∑ i ∈ s, l i ≤ 4*z*t := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty]; positivity
    obtain ⟨j,hj,h⟩ := s.exists_max_image l ne
    have jp := pos j hj
    let r := s.filter fun i => l i ≤ l j/2
    have small : r ⊂ s := by
      refine ⟨filter_subset _ _,fun hs => ?_⟩
      have a := (mem_filter.mp (hs hj)).2
      linarith
    have low := ih r small (by positivity : 0 ≤ l j/2)
      (fun i hi => pos i (small.1 hi)) (fun _ h => (mem_filter.mp h).2)
      (fun _ g => part _ (Subset.trans g small.1))
    have high : ∑ i ∈ s \ r, l i ≤ 2*z*l j := by
      apply le_of_mul_le_mul_left _ jp
      rw [mul_sum]
      have q := part (s \ r) sdiff_subset _ jp (fun i hi => h i (sdiff_subset hi))
      refine le_trans ?_ (show 2*(∑ i ∈ s \ r, l i^2) ≤ l j*(2*z*l j) by linarith)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have p := sdiff_subset hi
      have v : l j/2 ≤ l i := le_of_not_ge fun g => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨p,g⟩)
      nlinarith only [mul_le_mul_of_nonneg_right v (pos i p).le]
    rw [← sum_sdiff small.1]
    linarith only [low,high,mul_le_mul_of_nonneg_left (cap j hj) zp]

theorem tail_min (zp : 0 ≤ z)
    (pos : ∀ i ∈ s, 0 < l i) (en : ∑ i ∈ s, l i ≤ 1)
    (part : ∀ (r : Finset ι), r ⊆ s → ∀ a : ℝ, 0 < a →
      (∀ i ∈ r, l i ≤ a) → ∑ i ∈ r, (l i)^2 ≤ z*a^2) :
    ∑ i ∈ s, ∑ j ∈ s, min (l i) (l j) ≤ 8*z := by
  classical
  let w (i j : ι) := if l j ≤ l i then l j else 0
  have f : ∑ i ∈ s, ∑ j ∈ s, w i j ≤ 4*z := by
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 4*z) en)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [w,← sum_filter]
    exact cumulative_tail zp (pos i hi).le (fun _ h => pos _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) (fun _ h => part _ (Subset.trans h (filter_subset _ _)))
  refine le_trans (b:=∑ i ∈ s, ∑ j ∈ s, (w i j+w j i)) ?_ ?_
  · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    dsimp [w]
    split_ifs <;> have a := min_le_left (l i) (l j) <;> have b := min_le_right (l i) (l j) <;>
      linarith [pos i hi,pos j hj]
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => w j i)]
  linarith

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpThreshold -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The weighted estimate for the discarded directions avoids logarithmic loss. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : B₀ × C₀ → E} {d ρ γ : ℝ}

theorem low_squares (diag : Diagonal f (mat (raw y)) l)
    {r s : Finset ι} (hp : ∀ i ∈ r, 0 < l i) (low : ∀ i ∈ r, i ∉ s) :
    ∑ i ∈ r, l i ^2 ≤ ‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  rw [pair_norm f]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ r) (fun _ _ _ => sq_nonneg _))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (hp i hi).le (low_diagonal diag (low i hi)) 2

theorem weighted_small (diag : Diagonal f (mat (raw y)) l)
    (dp : 0 < d) {s : Finset ι} (hi : ∀ i ∈ s, 2/d < l i)
    (bad : ∀ w : ℝ, 1 ≤ w → ∃ r : Finset ι,
      (∀ i ∈ r, 2*w/d < l i) ∧ 16*d*‖raw ((axis f r)ᗮ.starProjection ∘ y)‖^2 < ρ*w^2)
    {u : Finset ι} (us : u ⊆ s) {b : ℝ} (bp : 0 < b) (cap : ∀ i ∈ u, l i ≤ b)
    (rp : 0 ≤ ρ) :
    ∑ i ∈ u, l i^2 ≤ (ρ*d/64)*b^2 := by
  rcases u.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]; positivity
  obtain ⟨j,hj⟩ := ne
  have q := ((div_lt_iff₀ dp).mp (hi j (us hj))).trans_le (mul_le_mul_of_nonneg_right (cap j hj) dp.le)
  obtain ⟨r,hr,m⟩ := bad (b*d/2) (by linarith)
  have v := low_squares (r:=u) (s:=r) diag
    (fun i h => lt_trans (by positivity) (hi i (us h))) (fun i h h' => by
      have e := (div_lt_iff₀ dp).mp (hr i h')
      linarith only [e, mul_le_mul_of_nonneg_right (cap i h) dp.le])
  refine v.trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*d)
  linarith only [m]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpPick -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A spectral cut with a linear bound on the reciprocal purity. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : B₀ × C₀ → E} {d ρ γ : ℝ}

theorem split_projected (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (y : B₀ × C₀ → E) :
    ‖raw (groupedRows y)‖^2 ≤
      2*((Fintype.card C₀:ℝ)*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2) +
      2*‖raw (groupedRows ((axis f s).starProjection ∘ y))‖^2 := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (trace_loss ((axis f s)ᗮ.starProjection ∘ y)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  simp only [raw_gram, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [grouped_split (axis f s) y]
  exact (show ∀ r v : ℝ, (r+v)^2 ≤ 2*r^2 + 2*v^2 from
    fun r v => by nlinarith only [sq_nonneg (r-v)]) _ _

theorem pick_weighted (diag : Diagonal f (mat (raw y)) l)
    (en : ∑ j, ‖y j‖^2 ≤ 1) (ac : Across y (3/d))
    (cost : ‖raw (groupedRows y)‖^2 = ρ) (dp : 0 < d) (card : (Fintype.card C₀:ℝ) = d)
    (gp : 0 < γ) (margin : ∀ w : ℝ, 1 ≤ w → 2*w/d+(Fintype.card ι:ℝ)*γ ≤ w*(3/d)) :
    ∃ (w : ℝ) (s : Finset ι), 1 ≤ w ∧ Separated s l γ ∧
      (∀ i ∈ s, 2*w/d < l i) ∧ (∀ i ∉ s, l i ≤ w*(3/d)) ∧
      ρ*w^2 ≤ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  by_contra bad
  have below (w : ℝ) (h : 1 ≤ w) : ∃ s : Finset ι,
      (∀ i ∈ s, 2*w/d < l i) ∧ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 < ρ*w^2 := by
    have wp : 0 < w := by linarith
    obtain ⟨s,sep,hi,lo⟩ := cut_position (by positivity) gp diag en (margin w h)
    exact ⟨s,hi,lt_of_not_ge fun q => bad ⟨w,s,h,sep,hi,lo,q⟩⟩
  obtain ⟨s,h,price⟩ := below 1 le_rfl
  rw [mul_one] at h
  rw [one_pow,mul_one] at price
  have rp : 0 ≤ ρ := by rw [← cost]; positivity
  have z : 0 ≤ ρ*d/64 := by positivity
  have tr : ∑ i ∈ s, l i ≤ 1 := by
    rw [← axis_trace diag]
    exact le_trans (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((axis f s).norm_starProjection_apply_le (y i)) 2) en
  have tail := tail_min z (fun i hi => lt_trans (by positivity) (h i hi)) tr
    (fun _ us _ bp cap => weighted_small diag dp h below us bp cap rp)
  have hi := (ac.trimmed_sum (by positivity) diag s).trans
    (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [show 8*(ρ*d/64)*(3/d)=3*ρ/8 by field_simp;ring] at hi
  have p := split_projected f s y
  rw [card,cost] at p
  linarith only [rp,hi,price,p]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpCut -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! A direct covariance cut with loss linear in the reciprocal purity. -/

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

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem Listed.direct {L₀ : (Vacant {tag} → D₀) ≃ (B₀ × D₀)}
    {x : B₀ × D₀ → E ⊗[ℝ] E}
    (g : Listed tag b₀ u L₀ x) (supp : ∀ j, u j ∈ P)
    (mov : Steady D b₀ u (40*δ)) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (flat : SliceFlat x (3/(finrank ℝ E:ℝ)))
    (ac : Across x (3/(finrank ℝ E:ℝ)))
    (h : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (B₀ × D₀) → E ⊗[ℝ] E) (c : ℝ),
      Listed tag b₀ v L₀ y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      1 ≤ c ∧ ‖raw (groupedRows x)‖^2*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have e := g.energy.ge.trans en
  obtain ⟨f,l,d⟩ := exists_diagonal (raw_cov e).symm
  have dim₀ : (Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [Fintype.card_fin,finrank_tensorProduct,Nat.cast_mul,sq]
  have tp : 0 < τ := dp.trans_le dim
  have margin (w : ℝ) (hw : 1 ≤ w) :
      2*w/(finrank ℝ E:ℝ)+(Fintype.card (Fin (finrank ℝ (E ⊗[ℝ] E))):ℝ)*(τ^4)⁻¹ ≤
      w*(3/(finrank ℝ E:ℝ)) := by
    rw [dim₀]
    exact mass_margin dp dim (one_le_mul_of_one_le_of_one_le hw (by linarith))
  obtain ⟨w,s,hw,sep,hi₀,lo₀,pay⟩ := pick_weighted d e ac rfl dp
    (by rw [Module.finrank_eq_card_basis b₀.toBasis]) (by positivity) margin
  have wp : 0 < w := by linarith
  let H := axis f s
  let y := Hᗮ.starProjection ∘ x
  let v (j : Ω → D₀) := mat (y (L₀ ((loneChart tag D₀ j).2))) (b₀ (loneChart tag D₀ j).1)
  have hv : Listed tag b₀ v L₀ y := fun _ => rfl
  have ap : 0 ≤ w*(3/(finrank ℝ E:ℝ)) := by positivity
  have big : 3/(finrank ℝ E:ℝ) ≤ w*(3/(finrank ℝ E:ℝ)) := le_mul_of_one_le_left (by positivity) hw
  have a : SliceFlat x (w*(3/(finrank ℝ E:ℝ))) :=
    ⟨fun t => (flat.left t).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _)),
      fun t => (flat.right t).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _))⟩
  refine ⟨v,y,w,hv,?_,?_,(g.trim hv mov en ?_).relax (mass_motion h dp dim nn),
    ⟨a.trim d b₀ s,ap,axis_frame d lo₀ ap⟩,hw,pay⟩
  · intro j
    rw [hv j]
    exact axis_keep (r₁:=s) d (fun _ h => lt_trans (by positivity) (hi₀ _ h)) (g.support supp) _ _
  · rw [hv.energy]
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Hᗮ.norm_starProjection_apply_le (x i)) 2).trans e
  intro V hV
  have t₀ := d.cut (X:=op (congrIsometry V V)) sep (by positivity) (g.fixed mov en V hV)
  rw [dim₀,← pow_mul] at t₀
  exact t₀

def TwoIndex.original (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {i.val} → D₀) ≃ (Vacant o → D₀) × D₀ :=
  (singleTail i.val D₀).symm.trans (h.tail D₀)

omit [Fintype Ω] [DecidableEq D₀] in
theorem TwoIndex.original_listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed i.val b₀ u (h.original D₀) (h.source b₀ u) := by
  intro v
  change u v = mat (h.source b₀ u (h.tail D₀ (Sketch.splitAt i.val D₀ v).2)) (b₀ (Sketch.splitAt i.val D₀ v).1)
  rw [h.single,reframe,pack_at,Prod.mk.eta,Equiv.symm_apply_apply]

theorem TwoIndex.direct (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (nn : 0 ≤ δ) :
    ∃ (v : (Ω → D₀) → E) (y : (Vacant o → D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed i.val b₀ v (h.original D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      1 ≤ c ∧ purity (splitSet o D₀) u*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have v := (h.original_listed b₀ u).direct support (move.relax (by linarith : 20*δ ≤ 40*δ))
    en flat across big dp dim nn
  rw [h.retained] at v
  exact v

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthSharpScale -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! Bounding both rescaling factors directly. -/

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

theorem direct_normalization {d m c : ℝ} {i j : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (one : 1 ≤ c) (cost : a*c^2 ≤ 16*d*m)
    (room : i < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t j ∧ (e*c)^2 ≤ d*power t j := by
  have v := (mul_le_mul_of_nonneg_right high.le (sq_nonneg c)).trans cost
  rw [invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  have q : c^2 ≤ d*power t j*m := calc
    _ ≤ power t i*(16*d*m) := v
    _ = d*(16*power t i)*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dp.le) mn
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big j))
    ((one_le_pow₀ one (n:=2)).trans q)
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFifthMassEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFifth

/-! The sharper bound pays for the next cutoff. -/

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

theorem square_cut {d : ℕ} (big : 120000000 ≤ t) (high : t^74349000 < d)
    (m : a^2 ≤ (d:ℝ)*power t 20740001) :
    a^2*(3/(d:ℝ))^2 ≤ invPower t 47755000 := by
  have b : 6000001 ≤ t := by omega
  have e : power t 74349000 ≤ (d:ℝ) := Nat.cast_le.mpr high.le
  have p := (power_pos b _).trans_le e
  refine (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans ?_
  rw [show (d:ℝ)*power t 20740001*(3/(d:ℝ))^2 = 9*power t 20740001*(d:ℝ)⁻¹ by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (power_pos b _) e)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (power_pos b _).le)).trans
    (power_inv_gain b (by decide) (by norm_num))

end

/-! On the normalized contraction only the loss from geometric thresholds enters the frame estimate. -/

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

theorem normalized_square {c : ℝ} {d : ℕ} (big : 120000000 ≤ t) (high : t^74349000 < d)
    (h : TripleFlat z (c*(3/(d:ℝ)))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀))
    (m : (a*c)^2 ≤ (d:ℝ)*power t 20740001) (en : a^2 * ∑ x, ‖u x‖^2 = 1) :
    power t 47705000 * ‖mat (raw (fun x => a • u x))‖ ≤ 1/8 ∧
    ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) (fun x => a • u x) ≤ invPower t 47704699 := by
  have e : a^2*(c*(3/(d:ℝ)))^2 ≤ invPower t 47755000 := by
    convert square_cut big high m using 1
    ring
  obtain ⟨l,q⟩ := normalization_margin big
  refine ⟨?_,?_⟩
  · have f := ((h.first_bound w eq).scale a).op (by positivity)
    exact (mul_le_mul_of_nonneg_left (f.trans e) (power_pos (by omega) _).le).trans l
  intro o ho
  rw [scale_purity]
  refine (mul_le_mul_of_nonneg_left (h.cuts w eq o ho) (sq_nonneg _)).trans ?_
  rw [show (a^2)^2*((c*(3/(d:ℝ)))^2*∑ x, ‖u x‖^2) =
      a^2*(c*(3/(d:ℝ)))^2 * (a^2*∑ x, ‖u x‖^2) by ring,en,mul_one]
  exact e.trans q

end

/-! The scale bound also suffices for the motion. -/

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

theorem normal_square {d : ℕ} (big : 120000000 ≤ t) (dim : (d:ℝ) ≤ testScale t)
    (p : 0 ≤ ε) (m : a^2 ≤ (d:ℝ)*power t 20740001) :
    a*(testScale t^30*ε) ≤ testScale t^60*ε := by
  have b : 6000001 ≤ t := by omega
  have f : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  have l := (pair_room big).2
  have vp := (pair_room big).1
  have x : power t 20740001 ≤ testScale t :=
    (power_mono b (by decide : 20740001 ≤ (74650000:ℕ))).trans
      (l.1.trans ((le_self_pow₀ (by linarith : 1 ≤ pairScale t)
        (by decide : (11:ℕ) ≠ 0)).trans l.2))
  have w : a ≤ testScale t := le_of_sq_le_sq (m.trans
    ((mul_le_mul dim x (power_pos b _).le (by linarith)).trans_eq (sq _).symm)) (by linarith)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ p
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ ap (by decide)))

end

/-! Use the covariance of the original slices. -/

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

variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem Selected.no_square_fourth {c ρ : ℝ} (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+37 ≤ t)
    (h : TripleFlat y (c*(3/(finrank ℝ E:ℝ)))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ j, x j = doubleRow b₀ y (j i₀) (j j₀) (j k₀))
    (support : ∀ j, x j ∈ Pᗮ)
    (high : invPower t 20740000 < ρ)
    (one : 1 ≤ c) (cost : ρ*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^30 * tightTime t k η i)) : False := by
  have big := z.big
  have fp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos (by omega) 74349000).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨a,ap,j,m,m₁⟩ := direct_normalization (j:=20740001) (by omega) high fp
    (sq_nonneg _) one cost (by decide)
  rw [← w.energy eq] at j
  obtain ⟨fl,cuts⟩ := normalized_square z.big z.high h w eq m₁ j
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have v := (move.scale ap.le).relax (normal_square big z.test_room.2.1 tp m)
  refine d.forbid_cuts z cap stop d.same ((scale_energy a x).trans j)
    (fun i => Pᗮ.smul_mem _ (support i)) v ?_ fl cuts
  rw [w.card]
  exact (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) t)

end

/-! A listed tensor can now be tested using the mass and scaled covariance. -/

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

theorem Selected.no_square_listed {c ρ : ℝ} (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+37 ≤ t)
    (h : TripleFlat z₁ (c*(3/(finrank ℝ E:ℝ)))) (eq : Listed tag b₀ x L₀ z₁)
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 20740000 < ρ)
    (one : 1 ≤ c) (cost : ρ*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw z₁‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^20 * tightTime t k η i)) : False := by
  refine d.no_square_fourth z cap stop h (lone_three tag) eq.twin
    (twin_support support b₀ {tag}) high one cost ?_
  refine (move.twin en {tag}).relax ?_
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have a := z.test_room.1
  have q : 2 ≤ testScale t := by linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ tp
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

end

/-! The screened contractions obey the claimed purity cutoff. -/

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

variable {i₀ j₀ : ↥o}

theorem Selected.no_square_triple (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^74892700) (stop : k+37 ≤ t)
    (h : TwoIndex i₀ j₀)
    (flat : SliceFlat (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 20740000 < purity (splitSet o D₀) x)
    (move : Steady (relatives u B) b₀ x (20 * tightTime t k η i)) : False := by
  have big := z.big
  have large : 6000001 ≤ t := by omega
  have dp : 0 < (finrank ℝ E:ℝ) :=
    (power_pos large 74349000).trans_le (Nat.cast_le.mpr z.high.le)
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  obtain ⟨v,y,c,l,r,e,m,f,w,a⟩ := h.direct flat across support en move
    z.test_room.1 dp z.test_room.2.1 tp
  exact d.no_square_listed z cap stop f l r e high w a m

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

omit [Nonempty D₀] in
theorem Selected.projected_slices (d : Selected t k (t^74892700) s B J K η i u P)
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

theorem Selected.screened_bound (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (size : o.card = 2)
    (moving : Steady (relatives u B) b₀ (screened z₀ o (Cᗮ.starProjection ∘ x))
      (20 * tightTime t k η i)) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t 20740000 := by
  obtain ⟨i₀,j₀,h⟩ := choose_pair size
  have step₀ : k+1 ≤ t := by omega
  by_contra! high
  exact d.no_square_triple z le_rfl stop h (d.projected_slices z step₀ ext al en move h)
    (h.across (d.projected_slices z step₀ ext al en move h.swap))
    (fun j => orthogonal_le ext.le (Cᗮ.smul_mem _ (proj_mem Cᗮ (x j))))
    ((masked_energy C o z₀ x).trans en) high moving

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

theorem Selected.no_harmonic (d : Selected t k (t^74892700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^74275000) (mat (raw x))) : False := by
  obtain ⟨o,size,high⟩ := d.steady_triple z stop ext al en support harm move ord spread
  obtain ⟨p₀,a₀,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have m := move.twice en al fix size (a₀.trans r₀) tp
  exact high.not_ge (d.screened_bound z stop ext al en move size m)

end

end ThirtyFifth
end Front
end BGT.Gap.Power.Rotations
end
