/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FineShadow
public import PowerGap.PackingScale
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctAbelianScale
public import PowerGap.SuccinctLocalChunkCell
public import PowerGap.SuccinctLocalProbes
public import PowerGap.SuccinctPowerSieve

/-! Pay for testing every conjugacy orbit via two covers by almost commuting families. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


set_option exponentiation.threshold 25000000

theorem local_meta_bound [Nontrivial E] (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : j ≤ n) (gain : (3/4:ℝ)^j ≤ invPower n 2020)
    (sm : η ≤ invPower n 2591) (size : n^643 ≤ 2^j) :
    MetaCost E ((n^6130)^j) η (invPower n 120)
      ((2^(j*finrank ℝ E))^j * 2^(j*finrank ℝ E)) := by
  have a := probe_cost_scale (E := E) big dim low gain (by decide : 636+4 ≤ 990)
  have d : invPower n 636+invPower n 636 ≤ invPower n (4*120+31) := by
    rw [← two_mul]
    exact invPower_gain big (by decide) (by norm_num)
  intro I fi s R D
  refine a.to_meta (I := I) (s := s) (R := R) (D := D) (abel_cost_bound (k := 640) big dim sm size)
    (abel_cost_bound (l := j) big dim d ?_) (by positivity)
  exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 120+3 ≤ 643)).trans size

omit [DecidableEq (Rot E)] in
theorem local_last_bound (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (size : n^643 ≤ 2^j) :
    AbelCost E (invPower n 116) (invPower n 5) (2^(j*finrank ℝ E)) :=
  abel_cost_bound big dim (invPower_mono big (by decide))
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 5+3 ≤ 643)).trans size)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A dimension-linear surcharge suffices when only the finest probes need external records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t : ℕ}
set_option exponentiation.threshold 25000000
variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] [Nontrivial E]

theorem local_budget (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13700000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹)
    (gap : CentralGap C (2^(t^8)) (invPower n 116) η)
    (sh : OrbitDecay C f (2^(t^7)) (t^2)) (unit : ∀ k ≤ t^2, f k 1)
    (first : ∀ X ∈ C, f 0 X) (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f (fun i => 16^i) C (t^2))^((n^6130)^(t^4)),
      ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) (invPower n 120))
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → invPower n 5 < ud (R i) (R k)) :
    s.card ≤ N^(t^4)*2^(t^15*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have gain := local_cost_gain big large hi
  have pr := probe_cost_scale (E := E) large dim lo gain (by decide : 116+4 ≤ 990)
  have a := local_probe_size big hi
  have b := local_reach big le_rfl a
  have z := local_meta_small big large hi le_rfl a sm
  have g := (local_power_size big hi (by decide : 643 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))
  have mp : 1 ≤ (n^6130)^(t^4) := by
    have : 0 < n := by omega
    exact Nat.one_le_pow _ _ (by positivity)
  have h := pr.count (local_meta_bound large dim lo gain z g) mp (by positivity)
    b.1 b.2 gap sh (fun i e => local_ceil big e.le) (fun _ _ => local_step _) unit
    rfl first ne eq np cut (local_last_bound large dim g) sep
  rw [mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ (local_charge big _))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A coarse cell containing near-central differences can be refined to polynomial accuracy at linear cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {I : Type} [Finite I] {s b : Finset I} {R : I → Rot E} {N M : ℕ}
  {D T : Finset (Rot E)}

theorem CentralGap.refine (gap : CentralGap C (l+l) δ η) (sym : C⁻¹ = C)
    (ac : AbelCost E η ρ N) (inside : D ⊆ C^l) (sub : T ⊆ D) (mesh : UDMesh D T δ)
    (ne : s.Nonempty) (mem : ∀ i ∈ s, R i ∈ D) :
    ∃ b, Shrink s b (T.card*N) ∧ Tight b R ρ := by
  obtain ⟨b,h,U,u,f⟩ := large_record ne (p := fun i U => ud (R i) U ≤ δ)
    (fun i hi => mesh _ (mem i hi))
  have y (i) (hi : i ∈ b) : U⁻¹*R i ∈ C^(l+l) :=
    sym_word_mul (sym_word_inv sym (inside (sub u))) (inside (mem i (h.1 hi)))
  have a : NearComm b (fun i => U⁻¹*R i) η := by
    intro i hi k hk
    rw [← ce.op_eq]
    apply gap _ (y i hi) _ _ (y k hk)
    rw [ud.unit_rel,ud.symm]
    exact f i hi
  obtain ⟨z,p,q⟩ := ac h.2.1 a
  refine ⟨z,h.trans p,?_⟩
  intro i hi k hk
  exact (ud.left U⁻¹ _ _).symm.trans_le (q i hi k hk)

theorem CentralGap.weaken (gap : CentralGap C (l+l) δ η) (one : 1 ∈ C) (sm : ε ≤ δ) :
    CentralGap C l ε η := by
  have h : C^l ⊆ C^(l+l) := pow_subset_pow_right one (by omega)
  exact fun _ u a _ v => gap _ (h u) (a.trans sm) _ (h v)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Add the cost of refining every coarse cell to the last test precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem final_cost (big : 6000001 ≤ t) (large : 6000001 ≤ n) (hi : n ≤ (2^t)^13700000)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) :
    η ≤ invPower n (4*120+31) ∧ n^(120+3) ≤ 2^(t^4) := by
  constructor
  · refine sm.trans ?_
    rw [invPower,inv_le_inv₀ (by positivity) (power_pos large _)]
    unfold power
    exact_mod_cast (local_power_size big hi (by decide : 4*120+31 ≤ 6130)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
        (by decide : 3 ≤ 8)))
  exact (local_power_size big hi (by decide : 120+3 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))

theorem final_sum (big : 6000001 ≤ t) (d m : ℕ) :
    (m*2^(t^4*d))^(t^4)*2^(t^15*d) ≤ m^(t^4)*2^(t^16*d) := by
  rw [mul_pow,mul_assoc,← pow_mul,← pow_add (2:ℕ)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [show t^4*d*t^4+t^15*d = (t^8+t^15)*d by ring]
  apply Nat.mul_le_mul_right
  have a := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 8 ≤ 15)
  have u := Nat.mul_le_mul_right (t^15) (show 2 ≤ t by omega)
  rw [show t*t^15 = t^16 by ring] at u
  omega

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Transfer a coarse record on all marked summands to an exponential displacement constraint. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

theorem Actions.transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13700000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C (2^(t^8)+2^(t^8)) (invPower n 5) η)
    (first : ∀ X ∈ C, Motion P b X (1/4))
    (ne : s.Nonempty) (eq : relatives s R = C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (R i) (R j)) :
    ∃ T ⊆ Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      s.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have one : 1 ∈ C := eq ▸ rel_one (R := R) ne
  have sym : C⁻¹ = C := eq ▸ relatives_inv s R
  let D := Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹
  have inside : D ⊆ C^(2^(t^8)) := filter_subset _ _
  have d : 1 ∈ D := mem_filter.mpr ⟨one_mem_pow one,act.zero (by positivity)⟩
  obtain ⟨T,u,w,y⟩ := ud.net D (invPower_pos large 5).le
  obtain ⟨U,a,_⟩ := y _ d
  have pos := card_pos.mpr (show T.Nonempty from ⟨U,a⟩)
  have f := final_cost big large hi sm
  have ac : AbelCost E η (invPower n 120) (2^(t^4*finrank ℝ E)) :=
    abel_cost_bound (k := 120) large dim f.1 f.2
  have pr : 1 ≤ (n^6130)^(t^4) := Nat.one_le_pow _ _ (by positivity)
  refine ⟨T,u,w,le_trans ?_ (final_sum big _ _)⟩
  refine local_budget big lo hi dim sm (gap.weaken one (invPower_mono large (by decide)))
    (act.decay (b := b) sub) (fun _ _ => act.zero (by positivity)) (fun X x => ?_)
    ne eq (by positivity) ?_ sep
  · exact (first _ x).mono (by norm_num)
  intro i h W z v r g
  refine gap.refine sym ac inside u y g ?_
  intro j e
  exact act.nearby sub one sym big (local_probe_size big hi) pr fine
    (show (R i)⁻¹*R j ∈ C from eq ▸ rel_pair h (r e)) z

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Translate a separated cell to a new alphabet of short words acting almost trivially on the prescribed summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem CentralGap.words (gap : CentralGap C l δ η) (one : 1 ∈ C)
    (inside : S ⊆ C^m) (fit : m*r ≤ l) : CentralGap S r δ η := by
  have h : S^r ⊆ C^l := fun _ x => pow_subset_pow_right one fit (word_charge inside x)
  exact fun _ x a _ y => gap _ (h x) a _ (h y)

theorem cluster_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (tight : Cluster P b S (1/2000+1/2000)) :
    ∃ T ⊆ nearby P b C ((m+m)*2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      S.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E) := by
  let R : S → Rot E := fun U => U.1
  let D := relatives S.attach R
  have a : D ⊆ C^(m+m) := by
    intro U u
    obtain ⟨x,_,y,_,rfl⟩ := unpack u
    exact sym_word_mul (sym_word_inv sym (inside x.2)) (inside y.2)
  have w : ∀ X ∈ D, Motion P b X (1/4) := by
    intro U u
    obtain ⟨x,_,y,_,rfl⟩ := unpack u
    exact (tight.motion act (fun _ z => closed_word sub (inside z)) x.2 y.2).mono (by norm_num)
  obtain ⟨T,d,g,p⟩ := act.transfer (fun _ z => closed_word sub (a z)) big lo hi dim sm fine
    (gap.words one a time) w (attach_nonempty_iff.mpr ne) (R := R) rfl
    (fun i _ j _ e => sep _ i.2 _ j.2 (fun u => e (Subtype.ext u)))
  rw [card_attach] at p
  refine ⟨T,?_,g,p⟩
  intro U u
  obtain ⟨h,v⟩ := mem_filter.mp (d u)
  exact mem_filter.mpr ⟨word_charge a h,v⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One reduction of the simultaneous coarse covering costs. The number of marked blocks is charged to full products once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {L d B : ℕ}

theorem reduce_cover (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (cover : ∀ i ∈ c, Shadow P i S (1/2000) (2^M))
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^B)
    (len : (m+m)*2^(t^8)*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000) (ih : CoveredProducts p d (2^L) N)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ d)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹) :
    ∃ T ⊆ C^((m+m)*2^(t^8)), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^L)) ∧ ∃ j : ℕ, N*j ≤ B ∧
      S.card ≤ 2^(M*j)*(T.card^(t^4)*2^(t^16*finrank ℝ E)) := by
  obtain ⟨b,h,u,w⟩ := mark_price act sub one norm pos non room bound (2^N)
  obtain ⟨A,x,y⟩ := cluster_many (b := b) ne (fun _ v => cover _ (h v))
  obtain ⟨T,j,v,s⟩ := cluster_transfer act sub one sym big lo hi dim sm fine gap time
    x.2.1 (x.1.trans inside) (fun _ a _ b e => sep _ (x.1 a) _ (x.1 b) e) y
  refine ⟨T,j.trans (filter_subset _ _),v,chunk_descend act sub one sym j (by positivity)
    len slack small ih dims prec (Nat.one_le_pow _ _ (by decide)) w,b.card,?_,?_⟩
  · rw [← pow_mul] at u
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
  rw [pow_mul]
  exact x.2.2.trans (Nat.mul_le_mul_left _ s)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! All the auxiliary records and the costs of the marked summands together consume at most half of the current exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {u v α β γ d w : ℕ}

theorem mark_charge (pos : 0 < v) (wage : 4*w ≤ v) (rate : α*v^2 ≤ β)
    (mark : β*j ≤ v*γ) :
    4*w*(α*j) ≤ γ := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ v*(v*(α*j)) := Nat.mul_le_mul_left v (Nat.mul_le_mul_right _ wage)
    _ = α*v^2*j := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ rate).trans mark

theorem next_payment (big : 2 ≤ t)
    (old : 2^γ ≤ u^w) (paid : u ≤ 2^α*(b^(t^4)*2^β))
    (x : 4*w*α ≤ γ) (y : 4*w*β ≤ γ) :
    2^γ ≤ b^(w*t^5) := by
  have s := old.trans (Nat.pow_le_pow_left paid w)
  rw [mul_left_comm (2^α) _ _,← pow_add,mul_pow,← pow_mul,← pow_mul] at s
  have p := Nat.pow_le_pow_left s 2
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul] at p
  have q : (α+β)*w*2 ≤ γ := by nlinarith only [x,y]
  have h : 2^γ ≤ b^(t^4*w*2) := by
    rw [pow_mul,sq] at p
    exact Nat.le_of_mul_le_mul_right
      (p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) q))) (by positivity)
  by_cases g : w = 0
  · simpa [g] using old
  have z : 0 < b := by
    have a := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
    by_contra! e
    have r : b = 0 := by omega
    rw [r,zero_pow (by positivity)] at h
    exact (by positivity : 0 < 2^γ).not_ge h
  exact h.trans (Nat.pow_le_pow_right z (by
    rw [show w*t^5 = t^4*w*t by ring]
    exact Nat.mul_le_mul_left _ big))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Set the coarse and fine bit counts so that the next marked cost is much smaller than the current fine count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {v u D R J : ℕ}

def shadowBits (m v R i : ℕ) := m*(2*v^(R+i))
def wordRate (t : ℕ) := 2*2^(t^8)
def cardRate (t : ℕ) := t^5

theorem shadow_start {m : ℕ} (big : 16 ≤ v) (high : D < R+J) (cap : m ≤ v^D) :
    16*m^2 ≤ shadowBits m v R J := by
  unfold shadowBits
  rw [show 16*m^2 = m*(16*m) by ring]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul big cap).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega : 0 < v) high).trans (by omega)

theorem shadow_margin {m : ℕ} (big : 16 ≤ v) (a : AtScale v R i u) (cap : m ≤ v^D) :
    shadowBits m v R (i+1)*v^2 ≤ u^(D+R+4) := by
  have e := a.lower
  unfold shadowBits
  rw [mul_assoc,add_assoc D R,pow_add u D]
  refine Nat.mul_le_mul (cap.trans (Nat.pow_le_pow_left e D)) ?_
  rw [← add_assoc,pow_succ,show 2*(v^(R+i)*v)*v^2 = v^(R+i)*(2*v^3) by ring,pow_add u]
  refine Nat.mul_le_mul a.left ?_
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ v)).trans
    ((by rw [← pow_succ'] : v*v^3 = v^4).trans_le (Nat.pow_le_pow_left e _))

theorem shadow_done (m : ℕ) (a : AtScale v R i u) :
    m*u^R ≤ shadowBits m v R i := Nat.mul_le_mul_left _ a.right

theorem word_rate (t m : ℕ) : m*wordRate t = (m+m)*2^(t^8) := by
  unfold wordRate
  ring

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Across all bit scales the alphabet loses one logarithmic factor per step. The same global product count pays at each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000
variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B : ℕ}

theorem chunk_loop (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : 2*(m*wordRate t^z) ≤ l)
    (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^(v*B))
    (len : m*wordRate t^z*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*n) ≤ B)
    (a : ℕ) (limit : a ≤ z) :
    ∃ T ⊆ C^(m*wordRate t^a), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^shadowBits boundDim v R (z-a))) ∧
      2^B ≤ T.card^(cardRate t^a) := by
  induction a with
  | zero =>
    rw [pow_zero,mul_one,Nat.sub_zero,pow_zero]
    exact ⟨S,inside,sep,fun _ h => chunk_volume (dims _ h) (shadow_start vg start allow),
      by simpa using many⟩
  | succ a ih =>
    obtain ⟨A,d,e,f,g⟩ := ih (by omega)
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    have wp : 0 < wordRate t := by unfold wordRate;positivity
    have an : A.Nonempty := by
      by_contra! h
      rw [h,card_empty,zero_pow (by positivity)] at g
      exact (by positivity : 0 < 2^B).not_ge g
    let j := z-(a+1)
    have step : z-a = j+1 := by unfold j;omega
    rw [step] at f
    obtain ⟨u,u₀⟩ := find_scale pr first j
    have ml : m*wordRate t^(a+1) ≤ m*wordRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right wp limit)
    have tx := (Nat.mul_le_mul_left 2 ml).trans time
    have lx := (Nat.mul_le_mul_right p ml).trans len
    rw [pow_succ,← mul_assoc m,word_rate] at lx
    rw [pow_succ,← mul_assoc m,word_rate,show ∀ r : ℕ, 2*(r*2^(t^8)) =
      r*(2^(t^8)+2^(t^8)) from fun _ => by ring] at tx
    obtain ⟨T,w,y,a₁,i,h,s⟩ := reduce_cover act sub one sym big lo hi dim sm fine gap
      tx an d e f norm pos non room bound lx slack small (ind u u₀.lower) dims prec
    rw [pow_succ,← mul_assoc m,word_rate,pow_succ]
    have wc : 4*cardRate t^a ≤ 4*cardRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by omega))
    refine ⟨T,w,y,fun i h => ?_,next_payment (by omega : 2 ≤ t) g s
      (mark_charge (by omega) (wc.trans wage) (shadow_fine (m:=boundDim) u₀.left) h)
      ((Nat.mul_le_mul wc (Nat.mul_le_mul_left _ dim)).trans rich)⟩
    obtain ⟨V,hv,b⟩ := a₁ i h
    exact ⟨V,hv.trans (Nat.pow_le_pow_right (by decide) (shadow_done boundDim u₀)),b⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Uniform local packing theorem on a family of summands. No independent multiplication of projection counts is assumed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000
variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B : ℕ}

variable {w : ℕ}

theorem all_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13700000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (wp : 0 < w) (len : w^r ≤ l) (endpt : n^3 < (v/2)^r*B)
    (products : wordRate t^z*p*c.card ≤ w) (reach : 2*wordRate t^z ≤ w)
    (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ) (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*n) ≤ B) :
    ∃ T ⊆ C^l, UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧
      2^B ≤ T.card^(cardRate t^z) := by
  obtain ⟨m,A,b,ml,g,a,e,y,h⟩ := chunk_window one big lo hi dim vg wp endpt len pay
    inside sep many
  have tx : 2*(m*wordRate t^z) ≤ l := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left m reach).trans ml
  have lx : m*wordRate t^z*p*c.card ≤ m*w := by
    rw [mul_assoc m,mul_assoc m]
    exact Nat.mul_le_mul_left m products
  obtain ⟨T,d,v₀,q,h₀⟩ := chunk_loop act sub one sym big lo hi dim sm fine gap tx
    a e y norm pos non room (fun _ u z => h _ (u.trans (pow_subset_pow_right one lx)) z)
    le_rfl slack small allow ind dims prec pr start first vg wage (rich.trans g) z le_rfl
  simp only [Nat.sub_self,shadowBits,Nat.add_zero] at q
  exact ⟨T,d.trans (pow_subset_pow_right one (by omega)),v₀,q,
    (Nat.pow_le_pow_right (by decide) g).trans h₀⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The logarithmic auxiliary parameter absorbs a fixed number of cover reductions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {u v : ℕ}

theorem log_lower_slope (high : 64 ≤ k) :
    13700000*(k+1)+1 ≤ 2^k := by
  induction k,high using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    omega

theorem local_log_small (high : 2^64 ≤ t) :
    t^13700000 ≤ 2^(t-1) := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have p := log_lower_slope a
  have w := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le _).trans ?_
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem choose_local_log (high : 2^k ≤ u) (large : 2^64 ≤ k) :
    ∃ t : ℕ, 6000001 ≤ t ∧ t^13700000 ≤ u ∧ u ≤ 2^t := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have e := local_log_small (show 2^64 ≤ Nat.log 2 u+1 by omega)
  rw [Nat.add_sub_cancel] at e
  exact ⟨Nat.log 2 u+1,by omega,e.trans (Nat.pow_log_le_self 2
    (show u ≠ 0 from (lt_of_lt_of_le (by positivity) high).ne')),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The fixed number of iterations, the marked price and the terminal logarithmic loss fit in the auxiliary parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 50000000
variable {t i b : ℕ}
set_option exponentiation.threshold 50000000
variable {v u d B L R A : ℕ}

theorem local_wage (big : 6000001 ≤ t) (lo : t^13700000 ≤ u) (base : u ≤ v^2) :
    4*cardRate t^877003 ≤ v ∧
    4*cardRate t^877003*t^16 ≤ u := by
  have pp : 0 < t := by omega
  have a : 4*cardRate t^877003 ≤ t^4385016 := by
    unfold cardRate
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans_eq (by rw [← pow_succ'])
  constructor
  · have h := Nat.pow_le_pow_left a 2
    rw [← pow_mul] at h
    by_contra! e
    exact (Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0)).not_ge
      (h.trans ((Nat.pow_le_pow_right pp (by decide : 4385016*2 ≤ 13700000)).trans
        (lo.trans base)))
  refine (Nat.mul_le_mul_right _ a).trans ?_
  rw [← pow_add]
  exact (Nat.pow_le_pow_right pp (by decide : 4385016+16 ≤ 13700000)).trans lo

theorem local_endpoint (vg : 16 ≤ v) (base : u ≤ v^2) (b : 0 < B) :
    (u^3000001)^3 < (v/2)^40000000*B := by
  have z : v ≤ (v/2)^2 := by
    have a : v ≤ 3*(v/2) := by omega
    exact a.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  have t := Nat.pow_le_pow_left (base.trans (Nat.pow_le_pow_left z 2)) (3000001*3)
  rw [← pow_mul,← pow_mul] at t
  rw [← pow_mul]
  exact lt_of_le_of_lt t ((Nat.pow_lt_pow_right (by omega : 1 < v/2)
    (by decide : 2*2*(3000001*3) < 40000000)).trans_le (Nat.le_mul_of_pos_right _ b))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
