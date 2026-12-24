/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.StrongStages
public import PowerGap.TightEndDiagonalSum
public import PowerGap.TightEndGramTrace
public import PowerGap.TightEndGramVacant
public import PowerGap.TightEndPartialOverlap
public import PowerGap.TightEndRowContraction
public import PowerGap.TightEndSteadyLedger
public import PowerGap.TightEndThreeSlots
public import PowerGap.TightEndWalshTags

/-! The tail on the restricted tensor is small enough even after multiplication by the marked coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {H : ℕ} {d r j β η δ u e : ℝ}

theorem Ledger.restricted_pay (c : Ledger H β d j 0 η)
    (rp : 0 ≤ r) (rank : r ≤ d) (jp : 1 ≤ j) (slots : j ≤ d) (ud : η ≤ δ)
    (paid : β*(r+j)^2*d⁻¹*u^2 ≤ δ) (tail : d*e ≤ η) (epos : 0 ≤ e) :
    β*(r+j)^2*d⁻¹*(2*(u^2+e)) ≤ 3*δ := by
  have p := c.base
  have dp := zero_lt_one.trans_le c.size
  have b : 8*β ≤ 1 := by
    have v := le_mul_of_one_le_left (sq_nonneg β) jp
    nlinarith only [v,c.pairs,c.tiny]
  have q := pow_le_pow_left₀ (by linarith only [rp,jp] : 0 ≤ r+j) (add_le_add rank slots) 2
  have h : β*(r+j)^2*d⁻¹*(2*e) ≤ η := by
    calc
      _ ≤ β*(d+d)^2*d⁻¹*(2*e) := by gcongr
      _ = (8*β)*(d*e) := by field_simp; ring
      _ ≤ 1*(d*e) := mul_le_mul_of_nonneg_right b (by positivity)
      _ ≤ η := by simpa only [one_mul] using tail
  linarith only [paid,h,ud]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The variance bound with the squared exceptional proportion for every remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem diagonal_close [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (harm : HarmAt b J K T i)
    {η δ u : ℝ} (c : Ledger H β (finrank ℝ E) (Fintype.card I) 0 η) (ud : η ≤ δ)
    (mask : energy (slotGate qᶜ i T) ≤ u)
    {ε' : ℝ} (g' : Tested b J K q H ε' (slotGate qᶜ i T)) (err' : 2*ε' ≤ ((2:ℝ)^H)⁻¹)
    (pay : β*(qᶜ.card+Fintype.card I:ℝ)^2*(finrank ℝ E:ℝ)⁻¹*u^2 ≤ δ)
    (low : (finrank ℝ E:ℝ)*(2*ε) ≤ 1)
    (tail : (finrank ℝ E:ℝ)*weight (2*β) (dust (I := I) H) ≤ η) :
    (finrank ℝ E:ℝ) * weight β (surplus (mark i (values q T))) ≤ 10000000*δ := by
  have p := c.base
  have np : 0 ≤ 2*β := by positivity
  have e := (le_mul_of_one_le_left (weight_pos np (dust_pos (I := I) H)) c.size).trans tail
  obtain ⟨_,y⟩ := ordinary_small s pos g norm err ord np c.price
    (e.trans (c.tiny.trans (by norm_num)))
  have w' := restricted_square s pos g' ((gate_energy _ _ _).trans norm) err' ord np c.price mask
  have v := steady_sum s pos g norm err (diagonal_incident s pos h harm np w') p
  have small : weight (2*β) (surplus (values q T)) ≤ 51001*η :=
    y.trans (by linarith only [c.cost,e])
  have jp : (1:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩ : 0 < Fintype.card I)
  have rank : (qᶜ.card:ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (card_le_univ qᶜ).trans_eq (Module.finrank_eq_card_basis b.toBasis).symm
  have cost := c.restricted_pay (by positivity) rank jp (by exact_mod_cast ord) ud pay tail
    (weight_pos np (dust_pos (I := I) H))
  have w := (mul_le_mul_of_nonneg_left (weight_dust_le (I := I) H p)
    (Nat.cast_nonneg (finrank ℝ E))).trans tail
  apply c.steady (weight_pos p (surplus_pos (mark_pos i (values_pos q T)))) w ud cost
    small (mark_zero s pos g norm c.level i) low
  rw [weight_surplus,sub_add_cancel] at *
  exact v



end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! There is room for the cost of taking the extra trace in the error term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 25000000

variable {t d u : ℕ}

theorem diagonal_dust (lo : 3 ≤ u) (hi : u ≤ 246550) (big : 6000001 ≤ t)
    (dim : d ≤ t^3000001) :
    2*((d:ℝ)^2*(tower t 246600)⁻¹) ≤ ((2:ℝ)^(t^u))⁻¹ := by
  have m : 2 ≤ tower t u := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by omega))
  have h := tower_pos t u
  change _ ≤ (tower t u)⁻¹
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) h,one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul m
    (pow_le_pow_left₀ (by positivity) (strong_dim big dim u (by omega)) 2)
      (sq_nonneg _) h.le) h.le).trans ?_
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by omega) (by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Admissible costs for the sampling calculation at a variable test depth. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

structure TierRange (l m k u a : ℕ) : Prop where
  grade : 2092949 ≤ a
  dim : 2094996 ≤ k
  order : l ≤ 493730
  samples : m ≤ 3000001
  cutoff : l < (u-1)+m
  two : l+1500 < m+m
  one : l+1500 < m+k
  basic : l+l+1500 < m+k
  empty : a+a+(a+a)+530 < m+k+(k+k)

theorem tier_ledger (big : 6000001 ≤ t) (rg : TierRange l m k u a)
    (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    Ledger (t^u) (2/power t m) d j 0 (power t 1500)⁻¹ := by
  have p : 0 < t := by omega
  have slots : (j:ℝ) ≤ 2*power t l := by unfold power; exact_mod_cast count
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have x : (0:ℝ)+j ≤ 8*power t l := by linarith only [slots,power_pos big l]
  refine ⟨one_le_pow₀ p,div_nonneg (by norm_num) (power_pos big _).le,
    (power_one big _).trans g,Nat.cast_nonneg _,?_,tier_pair big slots rg.two,
    tier_cross big slots g rg.one,tier_harmonic big le_rfl x g rg.basic⟩
  rw [← one_div]
  have b : (1000000:ℝ) ≤ power t 1500 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 1499 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (1000000:ℝ) ≤ 6000001*6000001).trans z
  exact one_div_le_one_div_of_le (by norm_num) b

theorem tier_pay (big : 6000001 ≤ t) {r : ℕ} (ex : r ≤ 4*t^a)
    (rg : TierRange l m k u a) (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    (2/power t m)*(r+j:ℝ)^2*(d:ℝ)⁻¹*
      (10*(r:ℝ)*(d:ℝ)⁻¹)^2 ≤ (power t 530)⁻¹ := by
  have p : 0 < t := by omega
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have v := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p
    (rg.order.trans (by have := rg.grade; omega : 493730 ≤ a))))
  have x : (r:ℝ)+j ≤ 8*power t a := by
    unfold power
    exact_mod_cast (by omega : r+j ≤ 8*t^a)
  exact empty_cost big (Nat.cast_nonneg r) x (by unfold power; exact_mod_cast ex) g rg.empty

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Pay all terms of the projected sum using the previous order of exclusion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

theorem tier_purity [Nonempty D] {u : ℕ} {ε : ℝ} (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (rg : TierRange L m k u (splitSize t (finrank ℝ E))) (dim : t^k ≤ finrank ℝ E) (count : Fintype.card I ≤ 2*t^L)
    (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 493960) (tower t 493840)⁻¹ Q)
    (norm : energy T ≤ 1)
    (budget : energy (slotGate qᶜ i T) ≤ 10*qᶜ.card*(finrank ℝ E:ℝ)⁻¹) (harm : HarmAt b J K T i)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (ε)^2) :
    (finrank ℝ E:ℝ)*weight (2/power t m) (surplus (mark i (values q T))) ≤
      10000000*(power t 530)⁻¹ := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp k).trans_le dim
  have small : Fintype.card I ≤ finrank ℝ E := by
    have x := rg.order
    have y := rg.dim
    exact count.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' t L).symm.le.trans ((Nat.pow_le_pow_right tp (by omega : L+1 ≤ k)).trans dim)))
  have g := tier_tests a tier rank good captures norm fix
  have ex := good.count.trans ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rank))
  have c := tier_ledger big rg dim count
  obtain ⟨err,low⟩ := tier_dust tier.low tier.bound big a.dim
  have g' := diagonal_tests a tier rank good captures norm i fix
  have e' := diagonal_dust tier.low tier.bound big
    ((Module.finrank_eq_card_basis b.toBasis).symm.le.trans a.dim)
  exact diagonal_close a.units pos g norm err small good harm c
    (inv_anti₀ (power_pos big _) (power_mono big (by decide))) budget g' e' (tier_pay big ex rg dim count) low
    (tier_tail tier.low big a.dim c.base
      (tier_ceiling big (by unfold power; exact_mod_cast count) rg.cutoff))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The deterministic repetitions also pay for the appended coordinate probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem walsh_pad_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (x y : I → D) :
    (univ.expect fun u : I → Table M D => rowGram (paddedRow (taggedRows f u)) x y) =
      (Fintype.card (M × (L → Bool))+1:ℝ) ^ Fintype.card I * diag x y := by
  simp only [rowGram,taggedRows,padded_inner]
  rw [mean_prod (fun i (w : Table M D) =>
    Fintype.card (M × (L → Bool)) * gram (tagged f w) (x i) (y i) + diag (x i) (y i))]
  simp only [expect_add_distrib,← mul_expect,mean_tagged M h,Fintype.expect_const,
    ← add_one_mul,prod_mul_distrib,diag_prod,prod_const,card_univ]

theorem walsh_pad_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f)
    (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => padEnergy (taggedRows f u) v) =
      (Fintype.card (M × (L → Bool))+1:ℝ) ^ Fintype.card I * ∑ x, ‖v x‖^2 := by
  simp only [padEnergy,row_energy,quad,expect_sum_comm,← expect_mul,walsh_pad_mean M h, mul_assoc]
  simp [diag,ite_mul,mul_sum]

theorem walsh_pad_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f)
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card (M × (L → Bool))) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => padEnergy (taggedRows f u) v) ≤
      2*Fintype.card (I → M × (L → Bool)) := by
  have a : (Fintype.card I:ℝ)*(1 / Fintype.card (M × (L → Bool))) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans fit
  rw [walsh_pad_total M h,Fintype.card_fun,Nat.cast_pow]
  refine (mul_le_of_le_one_right (by positivity) n).trans ?_
  rw [show (Fintype.card (M × (L → Bool))+1:ℝ) = (1+1/Fintype.card (M × (L → Bool))) * Fintype.card (M × (L → Bool)) by
    rw [add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)],mul_pow]
  exact mul_le_mul_of_nonneg_right ((short_power _ (by positivity) a).trans
    (by linarith only [a])) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! From weighted purity to the variance target. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 25000000
variable {t d j k l m a : ℕ}

theorem variance_target (big : 6000001 ≤ t) {d u : ℝ} (p : 0 < d)
    (small : d*u ≤ 10000000*(power t 530)⁻¹) :
    u ≤ (power t 3000521)⁻¹ * samplingScale (power t 3000001) d / 2 := by
  have w : (20000000:ℝ) ≤ power t 10 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 9 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (20000000:ℝ) ≤ 6000001*6000001).trans z
  have k : 2*(10000000*(power t 530)⁻¹) ≤ (power t 520)⁻¹ := by
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),
      one_mul,← power_mul t 10 520]
    exact mul_le_mul_of_nonneg_right (by linarith only [w]) (power_pos big _).le
  have y : (power t 3000521)⁻¹ * samplingScale (power t 3000001) d = (power t 520)⁻¹ / d := by
    rw [samplingScale,← mul_div_assoc,← power_mul t 520 3000001,mul_inv,
      mul_assoc,inv_mul_cancel₀ (power_pos big _).ne',mul_one]
  rw [y,le_div_iff₀ (by norm_num),le_div_iff₀ p]
  linarith only [small,k]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Control of the sample padding at an admissible order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

omit [DecidableEq I] in
theorem tier_pad (big : 6000001 ≤ t) {D : Type} [Fintype D] [Nonempty D] {M : Type}
    [Fintype M] [Nonempty M] (ord : Fintype.card I ≤ t^l) (rg : TierRange l m k u a)
    (dim : t^k ≤ Fintype.card D) :
    (Fintype.card I:ℝ)*(2 / Fintype.card (M × (WalshBits D → Bool))) ≤ 1/2 := by
  have x := rg.order
  have y := rg.dim
  have a : 4*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ((pow_succ' t l).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by omega : l+1 ≤ k)).trans (dim.trans
        ((bits_fit _).le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have g : (4:ℝ)*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by exact_mod_cast a
  linarith only [g]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Change of basis on the retained slots and on the contracted slots, in either order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

def retainedRows (V : Rot E) (a : s → D) (u : {k // k ∉ s} → D) :=
  ∑ x, twinKernel b V a x • v ((splitSet s D).symm (x,u))

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem twin_slices (V : Rot E) (a : s → D) (u : {k // k ∉ s} → D) :
    twinApply b v V ((splitSet s D).symm (a,u)) =
      twinApply b (retainedRows b s v V a) V u := by
  rw [twinApply,twinApply,← (splitSet s D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [retainedRows,smul_sum,smul_smul,twin_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem twin_slices_dot (V : Rot E) (a c : s → D) (i : D) :
    ∑ z, ⟪twinShift b v V ((splitSet s D).symm (c,z)),b i⟫ •
      V (twinShift b v V ((splitSet s D).symm (a,z))) =
    ∑ z, ⟪retainedRows b s v V c z,V (b i)⟫ • retainedRows b s v V a z := by
  have e (p : E) : ⟪V.symm p,b i⟫ = ⟪p,V (b i)⟫ := by
    rw [← V.inner_map_map (V.symm p) (b i),V.apply_symm_apply]
  simp only [twinShift,V.apply_symm_apply,e,twin_slices]
  exact twin_paired _ _ _ _ _

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq D] in
theorem retained_pairs (V : Rot E) (a c : s → D) (z : {k // k ∉ s} → D) (u : E) :
    ⟪retainedRows b s v V c z,u⟫ • retainedRows b s v V a z =
      ∑ x, ∑ y, (twinKernel b V a x*twinKernel b V c y) •
       (⟪v ((splitSet s D).symm (y,z)),u⟫ • v ((splitSet s D).symm (x,z))) := by
  simp only [retainedRows,sum_inner,real_inner_smul_left,smul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [smul_smul,sum_mul,sum_smul]
  exact sum_congr rfl fun y _ => by ring_nf

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A change in the initial unit tensor changes its reduced density by at most twice as much. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {X A B D E : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem mixedMass_bound (e : X ≃ A × B) (v w : X → E) :
    mixedMass e v w ≤ (∑ x, ‖v x‖^2)*(∑ x, ‖w x‖^2) := by
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),← e.symm.sum_comp (fun x => ‖w x‖^2),
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_mul_sum,mixedMass,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  have q : ‖mixedRows e v w (a,c)‖ ≤
      ∑ z : B, ‖v (e.symm (a,z))‖ * ‖w (e.symm (c,z))‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_tmul,le_refl]
  exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)

variable {I F : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def twinMixed (b : OrthonormalBasis D ℝ E) (s : Finset I) (v w : (I → D) → E)
    (x : Twin s → D) : E :=
  mat (mixedRows (splitSet s D) v w (twinEquiv s D x).1) (b (twinEquiv s D x).2)

theorem twin_mixed_norm (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (c : OrthonormalBasis (Twin s → D) ℝ F) (v w : (I → D) → E) :
    ‖pack c (twinMixed b s v w)‖^2 = mixedMass (splitSet s D) v w := by
  rw [pack_norm,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [mixedMass,twinMixed,Equiv.apply_symm_apply,pair_norm b]

theorem twin_distance (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (c : OrthonormalBasis (Twin s → D) ℝ F) (v w : (I → D) → E)
    (nv : ∑ x, ‖v x‖^2 ≤ 1) (nw : ∑ x, ‖w x‖^2 ≤ 1) :
    ‖pack c (twinRows b s v) - pack c (twinRows b s w)‖ ≤ 2*√(∑ x, ‖v x-w x‖^2) := by
  let f := fun x => v x-w x
  have e : pack c (twinRows b s v) - pack c (twinRows b s w) =
      pack c (twinMixed b s f v) + pack c (twinMixed b s w f) := by
    apply mat_injective
    ext z
    rw [← c.sum_repr' z,map_sum,map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,map_smul]
    congr 1
    simp only [map_sub,map_add,sub_apply,add_apply,pack_at,twinRows,twinMixed,mixedRows_basis,
      f,inner_sub_left,smul_sub,sub_smul,sum_sub_distrib]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),twin_mixed_norm]
    exact (mixedMass_bound _ _ _).trans (mul_le_of_le_one_right (by positivity) nv)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),twin_mixed_norm]
  exact (mixedMass_bound _ _ _).trans (mul_le_of_le_one_left (by positivity) nw)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Rotating the reduced density is equivalent to rotating the full tensor before discarding the other slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

omit [DecidableEq D] in
theorem twin_apply_expand (V : Rot E) (x : Twin s → D) :
    twinApply b (twinRows b s v) V x =
      ∑ a, ∑ c, (twinKernel b V (twinEquiv s D x).1.1 a *
        twinKernel b V (twinEquiv s D x).1.2 c) •
        mat (mixedRows (splitSet s D) v v (a,c)) (V (b (twinEquiv s D x).2)) := by
  rw [twinApply,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [twin_expand b s,twinRows,Equiv.apply_symm_apply,mul_smul]
  have h (q : E) (T : E →L[ℝ] E) :
      ∑ i, ⟪q,b i⟫ • T (b i) = T q := by
    conv => rhs; rw [← b.sum_repr' q,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,real_inner_comm]
  rw [← smul_sum,← smul_sum,h]

theorem twin_equivariant (V : Rot E) (x : Twin s → D) :
    V (twinRows b s (twinShift b v V) x) = twinApply b (twinRows b s v) V x := by
  rw [twin_apply_expand b s,twinRows,mixedRows_basis,map_sum]
  simp only [map_smul,twin_slices_dot b s v V,retained_pairs]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← smul_sum]
  congr 1
  simp only [mixedRows,mat_pure,map_sum,_root_.sum_apply,InnerProductSpace.rankOne_apply]

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem twin_change (V : Rot E) (x : I → D) :
    ‖v x-twinShift b v V x‖ = ‖entryLoss b v V x‖ := by
  rw [← V.norm_map (v x-_)]
  simp only [map_sub,twinShift,V.apply_symm_apply,entryLoss,twinApply,test,twinKernel]
  exact norm_sub_rev _ _

theorem twin_motion {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (c : OrthonormalBasis (I → D) ℝ F)
    (d : OrthonormalBasis (Twin s → D) ℝ G)
    (V : Rot E) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    ‖pack d (twinRows b s v)-rotateFirst b d V (pack d (twinRows b s v))‖ ≤
      2*‖pack c v-rotateFirst b c V (pack c v)‖ := by
  have h := twin_distance b s d v (twinShift b v V) norm
    ((twinShift_norm b v V).le.trans norm)
  simp_rw [twin_change b v V] at h
  rw [← displacement b c,Real.sqrt_sq (norm_nonneg _)] at h
  refine le_trans ?_ h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [displacement,pair_norm d]
  refine sum_le_sum fun x _ => ?_
  simp only [map_sub,sub_apply,pack_at]
  change ‖twinApply b (twinRows b s v) V x - V (twinRows b s v x)‖^2 ≤ _
  rw [← twin_equivariant,← map_sub,V.norm_map,norm_sub_rev]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Adjoin the output index as one more scalar variable. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def optionSlots (I D : Type) : (Option I → D) ≃ D × (I → D) :=
  Equiv.piOptionEquivProd

def scalars (x : Option I → D) := ⟪v (x ∘ some), b (x none)⟫

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem scalar_energy : energy (scalars b v) = ∑ x, ‖v x‖^2 := by
  rw [energy,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact b.sum_sq_inner_left (v x)

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem scalar_turn (V : Rot E) :
    turn b V (scalars b v) = scalars b (twinShift b v V) := by
  funext x
  rw [turn,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type,sum_comm,scalars]
  have eq (u : E) : ⟪V.symm u,b (x none)⟫ = ⟪V (b (x none)),u⟫ := by
    rw [← V.inner_map_map (V.symm u) (b (x none)),V.apply_symm_apply,real_inner_comm]
  rw [twinShift,eq,twinApply,inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_right,← b.sum_inner_mul_inner,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [twinKernel,Fintype.prod_option]
  change (⟪V (b (x none)), b z⟫ * twinKernel b V (x ∘ some) y) * ⟪v y, b z⟫ = _
  rw [real_inner_comm (v y) (b z)]
  ring

theorem scalar_motion {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (V : Rot E) (ε : ℝ) (fix : 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) :
    4*energy (fun x => scalars b v x - turn b V (scalars b v) x) ≤ ε^2 := by
  rw [scalar_turn]
  have eq : (fun x => scalars b v x - scalars b (twinShift b v V) x) =
      scalars b (fun y => v y - twinShift b v V y) :=
    funext fun x => (inner_sub_left _ _ _).symm
  rw [eq,scalar_energy]
  simp_rw [twin_change b v V]
  rw [← displacement b c]
  linarith only [pow_le_pow_left₀ (by positivity) fix 2]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The first covariance bounds the energy on the excluded coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

theorem gate_raw (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (w : Finset D) :
    energy (slotGate w none (scalars b v)) ≤ w.card * ‖mat (raw v)‖ := by
  rw [energy,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type]
  change ∑ a, ∑ x, (gate w a * ⟪v x,b a⟫)^2 ≤ _
  have e (a : D) : ∑ x, (gate w a * ⟪v x,b a⟫)^2 =
      if a ∈ w then ⟪mat (raw v) (b a),b a⟫ else 0 := by
    by_cases h : a ∈ w <;> simp [gate,h,mat_inner,raw,sum_inner,inner_tmul,sq]
  simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter]
  apply (sum_le_sum (g := fun _ => ‖mat (raw v)‖) fun a _ => ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul]
  exact (real_inner_le_norm _ _).trans (by
    rw [b.orthonormal.1 a,mul_one]
    exact ((mat (raw v)).le_opNorm (b a)).trans_eq (by rw [b.orthonormal.1 a,mul_one]))

theorem gate_flat (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (w : Finset D)
    (pos : 0 < finrank ℝ E) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10) :
    energy (slotGate w none (scalars b v)) ≤ 10*w.card*(finrank ℝ E:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr pos)]
  have m := mul_le_mul_of_nonneg_right (gate_raw b v w) (Nat.cast_nonneg (finrank ℝ E) : (0:ℝ) ≤ _)
  linarith only [m,mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg w.card)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The first-slot trace conditions become vanishing contractions at the extra index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

open Function

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem option_update (x : Option I → D) (j : I) (a d : D) :
    update (update x none a) (some j) d ∘ some =
      (splitAt j D).symm (d,fun u => x (some u.val)) := by
  apply (splitAt j D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · exact update_self _ _ _
  funext i
  change update (update x none a) (some j) d (some i.val) = x (some i.val)
  rw [update_of_ne (by simp [i.prop]),update_of_ne (by simp)]

omit [Fintype I] [DecidableEq D] in
theorem option_trace (j : I) (u : UnitIndex J K) (x : Option I → D) :
    traceAt (colours b J K u) none (some j) (scalars b v) x =
      ⟪unitTensor J K u,reframe (splitAt j D) b v (fun k => x (some k.val))⟫ := by
  rw [traceAt,sum_comm,pair_inner b]
  refine sum_congr rfl fun d _ => ?_
  rw [reframe,pack_at,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [scalars,option_update,update_of_ne (by simp : (none : Option I) ≠ some j),
    update_self,real_inner_comm (v _)]
  rfl

omit [DecidableEq D] [Fintype I] in
theorem scalar_harmonic
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    HarmAt b J K (scalars b v) none := by
  intro j ne u x
  cases j with
  | none => exact False.elim (ne rfl)
  | some j =>
    rw [option_trace]
    have m : unitTensor J K u ∈ pairSpace J K := (stdOrthonormalBasis ℝ (pairSpace J K) u).prop
    obtain ⟨⟨a,c,d,e⟩,w⟩ := m
    rw [← w]
    exact harm j _ a c d e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
