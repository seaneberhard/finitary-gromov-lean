/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTurnBad

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Rescale the padded probe estimate, preserving the cost of a linear record. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ}

theorem probe_large (big : 120000000 ≤ t) : 6000001 ≤ t^25 :=
  (by omega : 6000001 ≤ t).trans (Nat.le_self_pow (by decide) _)

theorem probe_power (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    d ≤ (t^25)^3000001 := by
  rw [← pow_mul]
  exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem probe_fee (big : 120000000 ≤ t) (fee : n ≤ t^27187000) (d : ℕ) :
    ((t^25)^9+3)*(n*d) ≤ d*t^27187899 := by
  have h : 3 ≤ t^225 := (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have c : (t^25)^9+3 ≤ t^226 := by
    rw [← pow_mul,show (25:ℕ)*9=225 by decide,pow_succ' t 225]
    exact (Nat.add_le_add_left h _).trans ((two_mul _).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega)))
  rw [mul_comm n,mul_left_comm _ d]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul c fee).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem probe_margin (big : 120000000 ≤ t) :
    14*(tower t 26268770)⁻¹ ≤ (tower (t^25) 758433)⁻¹ ∧
    (tower (t^25) 758433)⁻¹ ≤ (tower (t^25) 9)⁻¹ := by
  refine ⟨?_,inv_anti₀ (tower_pos _ _) (tower_mono (probe_large big) (by decide))⟩
  have b : 6000001 ≤ t := by omega
  have h : tower (t^25) 758433 = tower t 18960825 := by rw [tower,tower,← pow_mul]
  rw [h,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (14:ℝ) ≤ 80000).trans
    (tower_big b 18960825 (by decide))) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise b (by decide) (by omega)

end

/-! Account for both occurrences of each word in a test of a conjugated difference. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probes_short (large : tower t 26268770 ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹) :
    (↑(p^4:ℕ):ℝ)*δ ≤ (tower t 26268770)⁻¹ := by
  have a := (tower_one _ _).trans large
  have b := (tower_pos _ _).trans_le large
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left small (by positivity)).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ (p:ℝ)^4)).trans
    ((pow_succ _ _).symm.le.trans (pow_le_pow_right₀ a (by decide)))

variable [DecidableEq Ω]

theorem Turning.tracks (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (large : tower t 26268770 ≤ (p:ℝ)) (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (test : ∀ U ∈ D, TracksTest b₀ x U δ) (w : Z ∈ D^q) (l : X ∈ R) (r : Y ∈ R) :
    TracksTest b₀ x ((X*Z)⁻¹*(Y*Z)) ((tower (t^25) 758433)⁻¹) := by
  have v := test_power test w
  have s := probes_short large small
  have a := (test_power test (h.inWords l)).product v
  have b := (test_power test (h.inWords r)).product v
  intro u hu
  refine (a.inverse.product b u hu).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ (probe_margin big).1) (by positivity))
  linarith only [s,h.budget,tower_pos t 26268770,inv_pos.mpr (tower_pos t 26268770)]

end

/-! Pay only for the untagged probes on good coordinates. -/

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

theorem Turning.probe_cell (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (u₀ : Ω → Table M₀ D₀)
    (w : Z ∈ D^q) {r : Finset ↥R} (ne : r.Nonempty) :
    ∃ s, Shrink r s (2^(((t^25)^9+3)*(Fintype.card (Ω × M₀)*finrank ℝ E))) ∧
      ∀ a ∈ s, ∀ c ∈ s, ∀ i j,
        ‖((a.val*Z)⁻¹*(c.val*Z)) (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower (t^25) 9)⁻¹ := by
  let T := Ω × M₀
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b₀ z₀ (u₀ p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨s,sub,_,keep,rec⟩ := fix_tuple ne Subtype.val (fun x => Z (v (e.symm x)))
    (fun x => (Z.norm_map _).le.trans (vn _)) ((t^25)^9) (-1)
  refine ⟨s,labels_keep ne sub keep,fun a ha c hc i j => ?_⟩
  have m (p : T) : ‖((a.val*Z)⁻¹*(c.val*Z)) (v p)-v p‖ ≤ (tower (t^25) 9)⁻¹ := by
    have d := rec c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (a.val*Z).norm_map,map_sub]
    change ‖(a.val*Z) ((a.val*Z).symm ((c.val*Z) (v p)))-(a.val*Z) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b₀ _ tag (inv_nonneg.mpr (tower_pos _ _).le)
    j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := h.rotated rk fix w a.property c.property _ (bad _ (mem_compl.mp hx))
  rw [b₀.orthonormal.norm_eq_one,mul_one] at l
  exact l.trans ((probe_margin big).1.trans (probe_margin big).2)

end

/-! From fixed padded probes to a common output covariance. -/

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

omit [DecidableEq (Rot E)] in
theorem probe_output (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (ord : Fintype.card Ω ≤ t^12992000) (sz : Fintype.card M₀ ≤ t^27187000)
    (tr : TracksTest b₀ x X ((tower (t^25) 758433)⁻¹))
    (fix : ∀ i j, ‖X (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower (t^25) 9)⁻¹)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ‖op X * mat (sampled (taggedRows f u₀) x)-mat (sampled (taggedRows f u₀) x)‖ ≤
      (tower (t^25) 4)⁻¹ := by
  have tp : 0 < t := by omega
  have b := probe_large big
  have d : Fintype.card D₀ ≤ (t^25)^3000001 :=
    (Module.finrank_eq_card_basis b₀.toBasis).ge.trans (probe_power big dim)
  have o : Fintype.card Ω ≤ (t^25)^758421 := by
    rw [← pow_mul]
    exact ord.trans (Nat.pow_le_pow_right tp (by decide))
  have jo := o.trans (Nat.pow_le_pow_right (by omega : 0 < t^25) (by decide : 758421 ≤ (3000001:ℕ)))
  have m := probe_power big (sz.trans (Nat.pow_le_pow_right tp (by decide)))
  have all := walsh_card _ _ d m
  have ds : Fintype.card D₀ ≤ (t^25)^3000001 * (2*(t^25)^3000001) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e := padded_motion (u:=taggedRows f u₀) b₀ (inv_nonneg.mpr (tower_pos _ _).le)
    tr fix (walsh_cost b ds d) (walsh_cost b all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit b jo) energy
  exact e.trans (pad_total b jo (pad_test b (by decide : 6 ≤ 758427)
    (by decide : 758427 < 758433) le_rfl (by positivity) (array_size b d o)))

end

/-! The image of any well-conditioned restriction provides a common recovery projection. -/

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

def Visible (t : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∃ G : Submodule ℝ E, finrank ℝ Gᗮ*t^2 ≤ finrank ℝ E ∧
    ∀ x ∈ G, ‖x‖ ≤ tower (t^25) 3 * ‖W x‖

omit [DecidableEq (Rot E)] in
theorem Visible.image (v : Visible t W) :
    ∃ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E ∧
      ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower (t^25) 3 * ‖x‖ := by
  obtain ⟨G,n,g⟩ := v
  let L := G.map W.toLinearMap
  let f : G →ₗ[ℝ] L := LinearMap.codRestrict L (W.toLinearMap.comp G.subtype)
    (fun x => ⟨x,x.property,rfl⟩)
  have inj : Function.Injective f := by
    intro x y e
    have a : W (x:E) = W (y:E) := congrArg Subtype.val e
    have b := g ((x:E)-(y:E)) (G.sub_mem x.property y.property)
    rw [map_sub,a,sub_self,norm_zero,mul_zero] at b
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp b))
  have r : finrank ℝ G ≤ finrank ℝ L := LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨Lᗮ,(Nat.mul_le_mul_right _ ?_).trans n,?_⟩
  · have := L.finrank_add_finrank_orthogonal
    have := G.finrank_add_finrank_orthogonal
    omega
  rw [orthogonal_orthogonal]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,rfl,g _ hy⟩

omit [DecidableEq (Rot E)] in
theorem image_record (h : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ ε*‖x‖)
    (a : ‖M*W‖ ≤ δ) (p : 0 ≤ δ) (e : δ*ε ≤ σ) (s : 0 ≤ σ) :
    ‖M*Pᗮ.starProjection‖ ≤ σ := by
  refine opNorm_le_bound _ s (fun x => ?_)
  obtain ⟨y,g,b⟩ := h _ (proj_mem Pᗮ x)
  change ‖M (Pᗮ.starProjection x)‖ ≤ _
  rw [← g]
  exact ((M*W).le_opNorm y).trans ((mul_le_mul a b (norm_nonneg _) p).trans
    (by rw [← mul_assoc]; exact mul_le_mul e (Pᗮ.norm_starProjection_apply_le x) (norm_nonneg _) s))

end

/-! Recover the letter difference on the rotated image of a sample. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_resolution (big : 120000000 ≤ t) :
    (tower (t^25) 4)⁻¹*tower (t^25) 3 ≤ ((t:ℝ)^2)⁻¹ := by
  have h := probe_large big
  have tp : 0 < t := by omega
  have l : (t:ℝ)^2 ≤ tower (t^25) 3 := by
    rw [← Nat.cast_pow]
    apply strong_dim h _ _ (by decide)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by decide)
  rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left l (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

variable {Z : Rot E}

omit [DecidableEq (Rot E)] in
theorem probe_factor (big : 120000000 ≤ t)
    (pre : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower (t^25) 3 * ‖x‖)
    (near : ‖(op (X*Z)-op (Y*Z))*W‖ ≤ (tower (t^25) 4)⁻¹) :
    ‖(op X-op Y)-(op X-op Y)*tilted P Z‖ ≤ ((t:ℝ)^2)⁻¹ := by
  have h := image_record pre near (inv_nonneg.mpr (tower_pos _ _).le)
    (probe_resolution big) (by positivity)
  rw [← op_right Z,sub_mul,mul_assoc _ (tilted P Z),tilted,mul_assoc _ (op Z⁻¹),← map_mul,
    inv_mul_cancel,map_one,mul_one,← mul_assoc]
  rw [map_mul,map_mul,← sub_mul,show Pᗮ.starProjection = 1-P.starProjection from
    P.starProjection_orthogonal,mul_sub,mul_one] at h
  exact h

end

/-! A single successful inexpensive sample is incompatible with the separated words. -/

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

theorem Turning.no_sample (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (dim : finrank ℝ E ≤ t^71300000) (large : tower t 26268770 ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (ord : Fintype.card Ω ≤ t^12992000) (sz : Fintype.card M₀ ≤ t^27187000)
    (fee : Fintype.card Ω * Fintype.card M₀ ≤ t^27187000)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (test : ∀ U ∈ D, TracksTest b₀ x U δ)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ¬ Visible t (mat (sampled (taggedRows f u₀) x)) := by
  intro v
  obtain ⟨H,r,pre⟩ := v.image
  have m : (t:ℝ) ≤ p :=
    (strong_dim (t:=t) (by omega) (Nat.le_self_pow (by decide) t) 26268770 (by decide)).trans large
  rw [← Fintype.card_prod] at fee
  refine h.no_records big dim m r (probe_fee big fee _) ?_
  intro W w r₀ _ ne
  obtain ⟨s,k,rec⟩ := h.probe_cell big rk fix b₀ tag bad u₀ w ne
  refine ⟨s,k,fun a ha c hc => probe_factor big pre ?_⟩
  have tr := h.tracks big large small test w c.property a.property
  have near := probe_output big dim ord sz tr (rec _ hc _ ha) energy
  rw [← op_left (c.val*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,
    inv_mul_cancel,map_one,sub_mul,one_mul]
  exact near

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
