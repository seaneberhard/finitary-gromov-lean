/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetShiftFrame

/-! Transfer the trace estimate to a sample of coordinates without assuming trace control on the sample. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

structure Sampled (s : ℕ) (z : σ → ℂ) (S : Finset σ) (A L : ℕ) : Prop where
  pos : 0 < s
  root : ∀ i, z i ^ s = 1
  distance : ∀ {r : ℕ} {w : σ → ℂ}, A < s / Nat.gcd s r → 0 < r → r ≤ L →
    (∀ i ∈ S, w i ^ r = 1) → (S.card:ℝ) ≤ 2*((A:ℝ)*L)^2 * gap w z S

variable {s r A L : ℕ} {w z : σ → ℂ} {S : Finset σ} {ε : ℝ}

theorem Sampled.unit (c : Sampled s z S A L) (i : σ) : ‖z i‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (c.root i) c.pos.ne'

theorem sample {I : Type} [Fintype I] {Z : I → ℂ} (c : Controlled s Z ε)
    (root : ∀ i, z i ^ s = 1) (φ : σ → I) (inj : Set.InjOn φ S)
    (agree : ∀ i ∈ S, Z (φ i) = z i) (ap : 0 < A) (k : 0 < S.card)
    (room : 8*((Fintype.card I:ℝ)+((A+1)/2:ℕ)*ε) ≤ (S.card:ℝ)*((A+1)/2:ℕ))
    (L : ℕ) : Sampled s z S A L := by
  classical
  refine ⟨c.pos,root,?_⟩
  intro r w free rp len hw
  have : Nonempty σ := ⟨(card_pos.mp k).choose⟩
  let e := Function.invFunOn φ (S : Set σ)
  have sub : ∀ i ∈ S, e (φ i) = i := fun _ hi => inj.leftInvOn_invFunOn hi
  have rr : ∀ j ∈ S.image φ, (w ∘ e) j ^ r = 1 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [Function.comp_apply,sub i hi,hw i hi]
  have he : (S.image φ).card = S.card := card_image_of_injOn inj
  have d := c.distance free (S.image φ) ap (by rw [he]; exact room) rp len rr
  rw [he,sum_image inj] at d
  unfold gap
  refine d.trans_eq ?_
  congr 1
  exact sum_congr rfl fun i hi => by rw [Function.comp_apply,sub i hi,agree i hi]

end Growth.ScalarGrid.Sublist

end

/-! A close pair of samples has a small relative order in both directions. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

open Growth.ScalarGrid.Farey (flip off_grid common candidateOrders)
variable {s r A L J : ℕ} {w z : σ → ℂ} {S : Finset σ} {P : MvPolynomial σ ℂ}

theorem Sampled.close (cw : Sampled r w S A L) (cz : Sampled s z S A L)
    (h : Global r L A J w S P) (rl : r ≤ L) (sl : s ≤ L)
    (budget : S.card ≤ A^2*J) (diff : 0 < (mismatch w z S).card)
    (near : 4*((A:ℝ)*L)^2 * gap w z S < S.card) :
    P * onGrid r L A J w S ∈ (atPoint z)^(J+1) := by
  have short : 2*((A:ℝ)*L)^2 * gap w z S < S.card := by
    linarith only [near,(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have a : s / Nat.gcd r s ≤ A := by
    rw [Nat.gcd_comm]
    exact le_of_not_gt fun bad => short.not_ge
      (cz.distance bad cw.pos rl (fun i _ => cw.root i))
  have b : r / Nat.gcd r s ≤ A := by
    rw [flip cw.unit cz.unit] at short
    exact le_of_not_gt fun bad => short.not_ge
      (cw.distance bad cz.pos sl (fun i _ => cz.root i))
  by_cases n : ∃ i ∈ S, w i ^ r.gcd s ≠ 1
  · obtain ⟨i,hi,off⟩ := n
    have hd : r.gcd s ∈ divisors r := by
      have dv := Nat.gcd_dvd_left r s
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd cw.pos dv)),dv⟩
    have q := off_grid cw.pos rl (cw.root i) (Nat.gcd_dvd_left _ _)
      (Nat.gcd_pos_of_pos_left _ cw.pos) b off J
    exact Ideal.mul_mem_right _ _
      (h.vanishes _ hd ⟨i,hi,q⟩ s cz.pos sl rfl a z (fun i _ => cz.root i))
  have both : ∀ i ∈ S, w i ^ s = 1 ∧ z i ^ s = 1 := by
    intro i hi
    have wp : w i ^ r.gcd s = 1 := by
      by_contra bad
      exact n ⟨i,hi,bad⟩
    exact ⟨(pow_gcd_eq_one.mp wp).2,cz.root i⟩
  have mem : s ∈ candidateOrders r L A :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),cz.pos,a⟩
  have few : (mismatch w z S).card ≤ J := by
    by_contra! j
    have c : (S.card:ℝ) ≤ (A:ℝ)^2 * (mismatch w z S).card := by
      exact_mod_cast budget.trans (Nat.mul_le_mul_left _ j.le)
    have x := mul_le_mul_of_nonneg_left (common S cz.pos sl both) (sq_nonneg (A:ℝ))
    linarith only [x,c,near]
  have nz : ∀ i ∈ S, w i ≠ 0 := fun i _ => norm_ne_zero_iff.mp (by rw [cw.unit]; norm_num)
  exact Ideal.mul_mem_left _ _ (onGrid_hit mem nz both diff few)

end Growth.ScalarGrid.Sublist

end

/-! A simultaneous frame on the retained coordinates alone. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

open Growth.ScalarGrid.Row
variable {α : Type} [Fintype α] [DecidableEq α] {w : α → σ → ℂ} {S : Finset σ}
  {m : σ → σ} {r : α → ℕ} {L A J p : ℕ} {D t : ℝ}

theorem sample_frame (c : ∀ i, Sampled (r i) (w i) S A L) (h : ∀ i, Paired m (w i) S)
    (dist : Distinct w S univ) (rl : ∀ i, r i ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (budget : S.card ≤ A^2*J)
    (de : ∀ i, totalDegreeCost (r i) L A J S.card p ≤ D)
    (good : ∀ i, CostRange (r i) L A J S.card t) (g : GridBudget S.card L p t) (i : α) :
    ∃ P R V, Frame w J t D (totalMass S.card J L) (Row.error S.card J A L) i P R V := by
  have cw := c i
  have hw := h i
  have lp := cw.pos.trans_le (rl i)
  obtain ⟨R,e⟩ := global_exists cw.pos (rl i) ap J (w i) S
  have core := make_core e cw.pos cw.unit
  let U := R*onGrid (r i) L A J (w i) S
  let C₀ := cutoff m (w i) S A L
  let P := U*C₀
  let M := mesh (w i) S L p
  have v : eval (w i) M = 1 := mesh_one (w i) cw.unit lp _ _
  have val : eval (w i) C₀ = 1 := cap_one hw (width_pos ap lp).le _
  refine ⟨P*M,R*C₀*M,representative P M J,?_,?_,?_,?_,?_,repr_ok P M J,?_⟩
  · rw [map_mul,map_mul,core.one,val,v,one_mul,one_mul]
  · unfold P
    rw [← sub_mul,← sub_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ core.same)
  · have d : ((P*M).totalDegree:ℝ) ≤ (P.totalDegree:ℝ) + ↑(S.card*(p*(16*L))) := by
      exact_mod_cast (totalDegree_mul P M).trans (Nat.add_le_add_left
        (mesh_degree (w i) S L p) P.totalDegree)
    exact d.trans ((add_le_add_left (core.product_degree m) _).trans (de i))
  · exact (mass_mul _ _).trans ((mul_le_of_le_one_right (mass_nonneg _)
      (mesh_mass (w i) cw.unit lp S p)).trans (core.product_mass hw k lp ap))
  · rw [map_mul]
    exact (mass_mul _ _).trans (mul_le_mul (core.left hw k cw.unit lp ap (good i))
      (mesh_center cw.unit lp g) (mass_nonneg _) (by positivity))
  · have orders : Orders w S (univ.erase i) L r := ⟨fun j _ => (c j).pos,fun j _ => rl j,
      fun j _ a _ => (c j).root a⟩
    refine repr_total cw.unit g (dist.subset (erase_subset _ _)) orders ?_
    intro j hj
    rcases lt_or_ge (4*((A:ℝ)*L)^2*gap (w i) (w j) S) (S.card:ℝ) with near|far
    · exact Or.inl (Ideal.mul_mem_right _ _ (cw.close (c j) e (rl i) (rl j)
        budget (other dist hj) near))
    · exact Or.inr (core.right hw k (h j) (c j).unit lp ap far (good i))

end Growth.ScalarGrid.Sublist

end

/-! Translate a vanishing scaled jet back to a power of the point ideal. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

variable {t : ℝ} {w : σ → ℂ} {J : ℕ} {P Q : MvPolynomial σ ℂ}

theorem inverse_back (p : 0 < t) (w : σ → ℂ) (P : Poly) : TaylorJet.back w t (zoom w t P) = P := by
  have h : (TaylorJet.back w t).comp (zoom w t) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,zoom_C,TaylorJet.back,eval₂Hom_C,RingHom.id_apply]
    · intro i
      have nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
      rw [RingHom.comp_apply,zoom_X,map_add,map_mul,TaylorJet.back,eval₂Hom_C,eval₂Hom_C,
        eval₂Hom_X',translate,← mul_assoc,← map_mul,mul_inv_cancel₀ nz,map_one,one_mul,
        add_sub_cancel,RingHom.id_apply]
  exact DFunLike.congr_fun h P

theorem translated_order (w : σ → ℂ) (t : ℝ) (d : σ →₀ ℕ) (a : ℂ) :
    TaylorJet.back w t (monomial d a) ∈ (atPoint w)^(wt d) := by
  rw [TaylorJet.back,eval₂Hom_monomial]
  apply Ideal.mul_mem_left
  change (∏ i ∈ d.support, translate w t i ^ d i) ∈
    (atPoint w)^(∑ i ∈ d.support, d i)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  apply Ideal.pow_mem_pow
  rw [mem_at,translate,map_mul,map_sub,eval_X,eval_C,eval_C,sub_self,mul_zero]

theorem unscale (p : 0 < t) (h : cut J (zoom w t P) = 0) :
    P ∈ (atPoint w)^(J+1) := by
  have van := difference J (zoom w t P)
  rw [h,sub_zero] at van
  have b {Z : Poly} (v : Vanish (J+1) Z) : TaylorJet.back w t Z ∈ (atPoint w)^(J+1) := by
    rw [Z.as_sum,map_sum]
    apply Submodule.sum_mem
    intro d hd
    have le : J+1 ≤ wt d := le_of_not_gt fun bad => mem_support_iff.mp hd (v d bad)
    exact Ideal.pow_le_pow_right le (translated_order w t d (Z.coeff d))
  simpa only [inverse_back p] using b van

theorem unscale_pair (p : 0 < t) (h : cut J (zoom w t P) = cut J (zoom w t Q)) :
    P-Q ∈ (atPoint w)^(J+1) := by
  apply unscale p
  rw [map_sub,map_sub,h,sub_self]

end Growth.ScalarGrid.Sublist

end

/-! One weight for all assigned orders, using a common upper bound on the degree. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

open Growth.ScalarGrid.Row (totalDegreeCost GridBudget totalMass Distinct)

def scaleAt (k L : ℕ) (D : ℝ) : ℝ := (1+(↑(k*L):ℝ)^2+D+2*↑(16*L))⁻¹

variable {r k L A J p : ℕ} {D : ℝ}

theorem common_scale (ap : 0 < A) (d : totalDegreeCost r L A J k p ≤ D)
    (pow : k*L ≤ 2^p) :
    let t := scaleAt k L D
    0 ≤ D ∧ 0 < t ∧ t ≤ 1 ∧ CostRange r L A J k t ∧ GridBudget k L p t := by
  let B := 1+(↑(k*L):ℝ)^2+D+2*↑(16*L)
  have pr := price_positive r L J ap
  have a : 0 ≤ D := le_trans (by unfold totalDegreeCost; positivity) d
  have pos : 0 < B := by unfold B; positivity
  have w : (0:ℝ) ≤ ↑(16*L) := by positivity
  have v : (0:ℝ) ≤ ↑(k*(p*(16*L))) := by positivity
  have y : (0:ℝ) ≤ ↑(k*L) := by positivity
  have q := sq_nonneg (↑(k*L):ℝ)
  have b : (↑(k*L):ℝ)^2 ≤ B := by unfold B; linarith only [a,w]
  unfold totalDegreeCost at d
  have c : totalPrice r L A J ≤ B := by unfold B; linarith only [d,q,v,w,y]
  have x : (↑(16*L):ℝ) ≤ 1/2*B := by unfold B; linarith only [q,a]
  have e : (↑(k*(p*(16*L))):ℝ) ≤ B := by unfold B; linarith only [q,pr,w,y,d]
  have short {u : ℝ} (l : u ≤ B) : u*B⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul]; exact l
  change 0 ≤ D ∧ 0 < B⁻¹ ∧ B⁻¹ ≤ 1 ∧ CostRange r L A J k B⁻¹ ∧ GridBudget k L p B⁻¹
  refine ⟨a,inv_pos.mpr pos,?_,⟨by positivity,short b,short c⟩,by positivity,?_,pow,?_⟩
  · rw [inv_le_one₀ pos]
    unfold B
    linarith only [q,w,a]
  · rwa [← div_eq_mul_inv,div_le_iff₀ pos]
  · simpa only [Nat.cast_mul,mul_assoc] using short e

end Growth.ScalarGrid.Sublist

end
