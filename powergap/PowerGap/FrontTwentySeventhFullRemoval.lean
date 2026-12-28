/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRenewTensor

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The weighted recursion with the strengthened harmonic inequality supplied separately. Adapted from CutGram.close. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem close_with_fee [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K z H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    {r : ℝ} (fee : Fee b J K z T i (4*((r+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2))
    {η : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) r η)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * CutGram.weight β (surplus (mark i (values z T))) ≤ 10000000*η := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨x,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have v := marked_sum s pos g norm err fee p
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.reduce (weight_pos p (surplus_pos (mark_pos i (values_pos z T)))) w x
    (y.trans (by linarith only [c.cost,e])) (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v

end

/-! Tail of the weighted recurrence at cutoff t⁴. Adapted from CutGram.tier_tail. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem dim_ceiling (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    (d:ℝ) ≤ tower t 3 :=
  poly_under big dim ((by omega : 71300000 ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)

theorem growing_tail [Fintype I] (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ 1) :
    (d:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) (t^4)) ≤ invPower t 1500 := by
  have h : 6000001 ≤ t := by omega
  rw [invPower,weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos h _),one_mul]
  have f := absorb_exp p (t^3) (cost.trans (power_one h 3))
  have e : power t 1500 ≤ tower t 3 :=
    dim_ceiling big (Nat.pow_le_pow_right (by omega) (by decide))
  have w := dim_ceiling big dim
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos h _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t 3 * (tower t 3)^8 * tower t 3 ≤ tower t 4
  rw [← pow_succ',← pow_succ]
  exact tower_raise h (by decide) (by omega)

theorem growing_dust (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    2*(tower t 10)⁻¹ ≤ ((2:ℝ)^(t^4))⁻¹ ∧ (d:ℝ)*(2*(tower t 10)⁻¹) ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have m : 2 ≤ tower t 4 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big h _ (by decide))
  have a : 2*(tower t 10)⁻¹ ≤ (tower t 4)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))
  have w := (dim_ceiling big dim).trans (tower_mono h (by decide : 3 ≤ 4))
  exact ⟨a,(mul_le_mul w a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩

end

/-! Bounding the terms in the weighted recursion by powers of the parameter. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem growing_price (big : 120000000 ≤ t)
    (dim : t^70479000 ≤ d) (ord : j ≤ t^12992001) (rank : r ≤ t^27000000)
    (p : 0 ≤ β) (b : β ≤ invPower t 13007000) :
    Ledger (t^4) β d j r (invPower t 1500) ∧ (j:ℝ)*β ≤ 1 ∧ j ≤ d := by
  have h : 6000001 ≤ t := by omega
  have u : 0 < t := by omega
  have e : (d:ℝ)⁻¹ ≤ invPower t 70479000 :=
    inv_anti₀ (power_pos h _) (Nat.cast_le.mpr dim)
  have c : (j:ℝ) ≤ power t 12992001 := Nat.cast_le.mpr ord
  have g : (r:ℝ)+j ≤ power t 27000001 := by
    have x : (r:ℝ) ≤ power t 27000000 := Nat.cast_le.mpr rank
    have y := c.trans (power_mono h (by decide : 12992001 ≤ 27000000))
    linarith only [x,y,power_gain h (by decide : 27000000 < 27000001)
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have l : (j:ℝ)*β ≤ 1 :=
    (mul_le_mul c b p (power_pos h _).le).trans
      ((power_inv_bound h (by decide : 12992001+1500 ≤ 13007000)).trans (invPower_one h _))
  have dp : 0 < d := (pow_pos u _).trans_le dim
  refine ⟨⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity),p,by exact_mod_cast dp,
    Nat.cast_nonneg _, (invPower_tiny h (by decide)).trans (by norm_num),?_,?_,?_⟩,l,
      ord.trans ((Nat.pow_le_pow_right u (by decide)).trans dim)⟩
  · refine (mul_le_mul c (pow_le_pow_left₀ p b 2) (sq_nonneg _) (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by decide)
  · exact (mul_le_mul l e (by positivity) zero_le_one).trans
      (by rw [one_mul]; exact invPower_mono h (by decide))
  · have y := pow_le_pow_left₀ (by positivity) g 2
    refine (mul_le_mul (mul_le_mul b y (sq_nonneg _) (invPower_pos h _).le) e
      (by positivity) (mul_nonneg (invPower_pos h _).le (sq_nonneg _))).trans ?_
    rw [power_pow,mul_comm (invPower _ _),mul_assoc,invPower_mul]
    exact power_inv_bound h (by decide)

end

/-! Probe count for the full test, and conversion back to its variance threshold. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open CutGram
variable {t d r : ℕ} {β : ℝ}

theorem growing_probes (big : 120000000 ≤ t) (ord : j ≤ t^12992000) :
    4*j ≤ t^13022000 ∧ j*t^13022000 ≤ t^27187000 ∧
    j+1 ≤ t^12992001 := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)

  · rw [show (12992001:ℕ)=12992000+1 by decide,pow_succ']
    have v : 0 < t^12992000 := by positivity
    have m := Nat.mul_le_mul_right (t^12992000) (by omega : 2 ≤ t)
    omega

theorem growing_rate (big : 120000000 ≤ t) :
    0 ≤ 2/power t 13022000 ∧ 2/power t 13022000 ≤ invPower t 13007000 ∧
    10000000*invPower t 1500 ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have v := power_pos h 13022000
  refine ⟨by positivity,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact invPower_gain h (by decide) (by norm_num)
  · have w : 10000000 ≤ (t:ℝ) := by exact_mod_cast (by omega : 10000000 ≤ t)
    have e : 10000000 ≤ power t 1 := by simpa [power] using w
    exact (mul_le_mul_of_nonneg_right e (invPower_pos h _).le).trans
      (power_inv_bound h (by decide))

end

/-! From tested covariances to the sign bound at the full order. -/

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

variable {z₁ : Finset D₀}

theorem FieldData.growing_sum (z : FieldData t p s B J K η)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (rank : finrank ℝ (extra P C) ≤ t^44355000)
    (ord : Fintype.card Ω ≤ t^12992000)
    (en : ∑ j, ‖x j‖^2 ≤ 1) (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (flat : (finrank ℝ E:ℝ)*(∑ j, ‖(extra P C).starProjection (x j)‖^2) ≤
      400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω))
    (test : Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ (scalars b₀ x)) :
    (finrank ℝ E:ℝ)*signLoss (power t 13022000) z₀ (Cᗮ.starProjection ∘ x) ≤
      invPower t 517 := by
  have pos := (Nat.zero_le _).trans_lt z.high
  have size : Fintype.card (Option Ω) ≤ t^12992001 := by
    rw [Fintype.card_option]
    exact (growing_probes z.big ord).2.2
  have count := (aligned_extra_count al g).trans rank
  have r := output_charge z.units pos pc cc al g support (scalar_harmonic b₀ x harm)
  let d := (finrank ℝ E:ℝ)
  let j := (Fintype.card (Option Ω):ℝ)
  let A := power t 44355000
  let R := power t 27000000
  have h : 6000001 ≤ t := le_trans (by decide) z.big
  have ord₀ : (Fintype.card Ω:ℝ) ≤ j := by
    dsimp only [j]; rw [Fintype.card_option]; exact_mod_cast Nat.le_succ _
  have add : (finrank ℝ (extra P C):ℝ) ≤ A := Nat.cast_le.mpr rank
  have ce : ((z₀ᶜ ∩ z₁).card:ℝ) ≤ A := Nat.cast_le.mpr count
  have je : j ≤ A := Nat.cast_le.mpr (size.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have fee (S : Finset (Option Ω)) :
      up (owed b₀ J K z₀ (scalars b₀ x) none) S ≤ 4*((R+j)*d⁻¹)^2/256 := by
    refine (r S).trans (smaller_cost (Nat.cast_pos.mpr pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by positivity) ce je (flat.trans (mul_le_mul_of_nonneg_left (add_le_add add ord₀) (by norm_num)))
      (rank_room h (b:=70479000) (Nat.cast_le.mpr z.high.le) (by decide)))
  obtain ⟨p,b,y⟩ := growing_rate z.big
  obtain ⟨l,c,w⟩ := growing_price z.big z.high.le size le_rfl p b
  obtain ⟨low,small⟩ := growing_dust z.big z.dim
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have v := close_uniform z.units pos test norm low w fee c l small (growing_tail z.big z.dim p c)
  exact (mul_le_mul_of_nonneg_left (option_sum b₀ x p al) (Nat.cast_nonneg _)).trans (v.trans y)

end

/-! The growing-order exclusion on a common pair of aligned spaces. -/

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

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.high_residual (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (ord : Fintype.card Ω ≤ t^12992000) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) (rankTime t k η i) := by
  intro T en flat defect move
  by_contra! h
  obtain ⟨x,l,su,f,m,o,w⟩ := d.flat_tensor z ord h.le en flat defect move
  obtain ⟨pos,pa,ta,ti,cl⟩ := d.time_cost z (by omega)
  have tp := z.room.1
  have big := z.big
  have bound := mul_le_mul_of_nonneg_right
    (tower_big (by omega : 6000001 ≤ t) 20 (by decide)) pos
  have m₁ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      tower t 20*rankTime t k η i by linarith only [bound,pos])
  have m₂ := m.relax (show 2*(rankTime t k η i+4*rankTime t k η i) ≤
      pairScale t * rankTime t k η i by
    linarith only [pos,mul_le_mul_of_nonneg_right (pair_room z.big).1 pos])
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have test := d.many_tests z stop ext fix al norm
    (fun V hv => scalar_motion b₀ x (rowBasis Ω D₀) V _ (m₁ V hv))
  have up := z.growing_sum d.field ext.field al g (extra_count tp ext.added) ord l su f (o C) test
  have first := m₂.relax (pa.trans (ta.trans (ti.trans cl)))
  obtain ⟨pad,fee,_⟩ := growing_probes z.big ord
  exact (z.sign_criterion (d.keep tp le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    (pow_pos tp _) (Nat.pow_le_pow_right tp (by decide)) fee pad ext.rank
    (fun V hv => (fix V hv).trans (ti.trans cl)) al l w (first.first l) first.tracks).not_ge up

end

/-! Removing one slot for the original alphabet, at all required orders using a single basis. -/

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

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

def ReductionAt (b₀ : OrthonormalBasis D₀ ℝ E)
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (t : ℕ) (μ δ : ℝ) : Prop :=
  ∀ {Ω F : Type} [Fintype Ω] [DecidableEq Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], Fintype.card Ω ≤ t^12992000 →
      ∀ c₀ : OrthonormalBasis (Ω → D₀) ℝ F,
        Removal b₀ c₀ s B (inserts b₀ c₀ J K) Q t μ δ

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.full_removal (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (cap : Captures (relatives s B) id (t^70405000) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ReductionAt b₀ s B J K Q t (clockAt t η k) δ := by
  intro Ω F _ _ _ _ _ ord c T ε en mo ep cost
  have st := inserts_stable b₀ c z.left z.right
  refine z.one_removal (stay z.ne _) ord st ?_ cap dp le_rfl
    (z.later (by omega : k ≤ t)).2.1 en mo ep cost
  intro Y n f l m
  have price := (rank_range (k:=k) z.big z.room.2.1.le d.step.le).1
  exact d.high_residual z stop ext fix al g ord c Y n f l
    (fun V hv => (m V (rel_sub d.sub.1 hv)).trans price)

theorem FieldData.full_removal (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (cap : Captures (relatives s B) id (t^70405000) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ReductionAt b s B J K Q t (clockAt t η k) δ := by
  have : NeZero (finrank ℝ E) := ⟨(lt_of_le_of_lt (Nat.zero_le _) z.high).ne'⟩
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^71542700)
  obtain ⟨C,ext,fix,_⟩ := d.tight z le_rfl (by omega)
  obtain ⟨b,a,e,x,y⟩ := align_two ext.le
  exact ⟨b,d.full_removal z stop ext fix x y cap dp⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
