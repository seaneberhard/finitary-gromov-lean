/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldAdaptive
public import PowerGap.FoldAmplify
public import PowerGap.LocalQuadratic
public import PowerGap.AbelianScale

/-! A one-step local entropy bound without separation of the covering centres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

open scoped commutatorElement
variable {S : Finset (Rot E)} {a J B H L N M l₀ j R t₀ : ℕ} {r : ℝ}
variable {F : Finset (E →L[ℝ] E)} {X : Rot E} {t : ℕ → ℕ}

theorem product_near (near : ∀ U ∈ D, ud U 1 ≤ ε) (x : X ∈ D^L) :
    ud X 1 ≤ L*ε := by
  induction L generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    simp [x,ud]
  | succ L ih =>
    rw [pow_succ] at x
    obtain ⟨U,u,V,v,rfl⟩ := mem_mul.mp x
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ud.unit_mul U V).trans (add_le_add (ih u) (near V v))

theorem relative_near (close : ∀ U ∈ S, ud U 1 ≤ r)
    (x : X ∈ (relatives S id)^L) : ud X 1 ≤ L*(2*r) := by
  apply product_near _ x
  intro W w
  obtain ⟨U,u,V,v,rfl⟩ := unpack w
  rw [ud.unit_rel, two_mul]
  exact (ud.tri _ 1 _).trans (add_le_add (close U u) ((ud.symm _ _).trans_le (close V v)))

theorem relative_length (one : 1 ∈ C) (sym : C⁻¹ = C) (letters : S ⊆ C^l₀)
    (x : X ∈ (relatives S id)^L) : X ∈ C^((l₀+l₀)*L) := by
  refine Batch.grow ?_ one le_rfl x
  intro W w
  obtain ⟨U,u,V,v,rfl⟩ := unpack w
  exact sym_word_mul (sym_word_inv sym (letters u)) (letters v)

theorem abel_card (ab : AbelCost E η ε M) (ne : S.Nonempty) (sep : UDSeparated S ε)
    (h : ∀ U ∈ relatives S id, ∀ V ∈ relatives S id, ce U V ≤ η) : S.card ≤ M := by
  classical
  obtain ⟨Z,z⟩ := ne
  let Y : S → Rot E := fun i => Z⁻¹*i.val
  have s (i : S) : Y i ∈ relatives S id := rel_pair z i.property
  have q : NearComm univ Y η := by
    intro i _ j _
    rw [← ce.op_eq]
    exact h _ (s i) _ (s j)
  have ne' : (univ : Finset S).Nonempty := ⟨⟨Z,z⟩,mem_univ _⟩
  obtain ⟨b,u,c⟩ := ab ne' q
  have p : b.card ≤ 1 := by
    apply card_le_one.mpr
    intro i x j y
    apply Subtype.ext
    by_contra e
    have h' := c i x j y
    simp only [Y, ud.left] at h'
    exact (sep _ i.property _ j.property e).not_ge h'
  have a := u.2.2.trans (Nat.mul_le_mul_left M p)
  simpa only [card_univ,Fintype.card_coe,mul_one] using a

variable [FiniteDimensional ℝ E]

theorem probe_record (one : 1 ∈ C) (sym : C⁻¹ = C) (x : X ∈ C^L) (letters : S ⊆ C^L)
    (rp : 0 < r) (small : r ≤ 1/8) (dim : √(finrank ℝ E:ℝ)*(4*r) ≤ 1)
    (near : (2*ud X 1)^2 ≤ r) (close : ∀ U ∈ S, ud U 1 ≤ r)
    (room : 4*r*((2*(a+1)*J : ℕ):ℝ) ≤ 1/2)
    (len : L*(1+4^(2*(a+1)))^J ≤ R)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) < r^(a+1+(a+2)*(2*(a+1)*J)))
    (cover : ∀ U ∈ C^R, ∃ Y ∈ F, ‖op U - Y‖ ≤ ε)
    (size : F.card ≤ N^J) (jp : 0 < J) (fine : 2*r^a ≤ σ) (ne : S.Nonempty) :
    ∃ b, Shrink S b N ∧ Tight b (fun U => ⁅U,X⁆) σ := by
  obtain ⟨W,w,s,c⟩ := net_exists S (fun U => op ⁅U,X⁆) (pow_pos rp a).le
  have bound : W.card ≤ N :=
    (Nat.pow_le_pow_iff_left jp.ne').mp ((Digits.amplify one sym x (subset_trans w letters)
      rp small dim near (fun U u => close U (w u))
      (fun U u V v e => (s U u V v e).le) room len scale cover).trans size)
  obtain ⟨b,u,Z,_,z⟩ := large_record (p := fun U V => ud ⁅U,X⁆ ⁅V,X⁆ ≤ r^a) ne c
  refine ⟨b,⟨u.1,u.2.1, u.2.2.trans (Nat.mul_le_mul_right _ bound)⟩,?_⟩
  intro U h V g
  apply (ud.tri _ ⁅Z,X⁆ _).trans
  rw [ud.symm ⁅Z,X⁆ ⁅V,X⁆]
  exact (add_le_add (z U h) (z V g)).trans ((two_mul _).symm.trans_le fine)

theorem cell (sch : Schedule n B H k m t ρ σ σ) (dim : finrank ℝ E ≤ n)
    (rp : 0 < r) (small : r ≤ 1/8) (thin : √(finrank ℝ E:ℝ)*(4*r) ≤ 1)
    (reach : (2*(((m^H:ℕ):ℝ)*(2*r)))^2 ≤ r) (close : ∀ U ∈ S, ud U 1 ≤ r)
    (pp : 0 ≤ ρ) (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (space : 2*((B^H:ℕ):ℝ)*ρ + 2*((2:ℝ)^j)⁻¹ ≤ η)
    (room : 4*r*((2*(a+1)*J : ℕ):ℝ) ≤ 1/2)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (letters : S ⊆ C^l₀)
    (len : (l₀+l₀)*m^H*(1+4^(2*(a+1)))^J ≤ R)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) < r^(a+1+(a+2)*(2*(a+1)*J)))
    (cover : ∀ U ∈ C^R, ∃ Y ∈ F, ‖op U - Y‖ ≤ ε)
    (size : F.card ≤ N^J) (np : 1 ≤ N) (jp : 0 < J) (fine : 2*r^a ≤ σ)
    (ab : AbelCost E η τ M) (sep : UDSeparated S τ) : S.card ≤ N^(H*m)*M := by
  rcases S.eq_empty_or_nonempty with h|ne
  · simp [h]
  let D := relatives S id
  have p : 1 ≤ m := (Nat.le_add_right _ _).trans sch.slots
  have l : C^l₀ ⊆ C^((l₀+l₀)*m^H) :=
    pow_subset_pow_right one ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_right _ (pow_pos p _)))
  have recd (X : Rot E) (x : X ∈ D^(m^H)) (v : Finset (Rot E)) (v₁ : v ⊆ S) (v₂ : v.Nonempty) :
      ∃ b, Shrink v b N ∧ Tight b (fun U => ⁅U,X⁆) σ := by
    have h := relative_near close x
    have near := (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (ud.nonneg X 1))
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) 2).trans reach
    exact probe_record one sym (relative_length one sym letters x)
      (subset_trans v₁ (subset_trans letters l)) rp small thin near
      (fun U u => close U (v₁ u)) room len scale cover size jp fine v₂
  have h : Schedule n B H k m t ρ (((1:ℕ):ℝ)*σ) σ := by simpa using sch
  obtain ⟨b,u,g⟩ := adaptive (R := id) (L := 1) h dim (rel_one ne) pp enough space ne np recd
  have c := abel_card ab u.2.1 (fun U x V y => sep U (u.1 x) V (u.1 y)) (by
    intro U x V y
    exact g U x V (rel_sub u.1 y) (by rwa [pow_one]))
  exact u.2.2.trans (Nat.mul_le_mul_left _ c)

end BGT.Gap.Power.Rotations.ShortProbes
