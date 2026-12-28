/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldLocal

/-! Extraction from an arbitrary indexed family, allowing multiplicities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable [FiniteDimensional ℝ E]
variable {J B H K N l₀ j R h : ℕ}
variable {F : Finset (E →L[ℝ] E)}

variable {I : Type} {s₀ : Finset I} {Y : I → Rot E}

theorem local_record (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : 100 ≤ K) (ks : 1 ≤ k) (slots : 1+B*k ≤ m)
    (width : m ≤ n) (gain : 32*n^3 ≤ 2^k) (kn : k ≤ n)
    (words : m^H ≤ n^6) (dyad : 4*n^(12*(K*2^h)) ≤ 2^j)
    (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (step : 2*(separationIndex H+1) ≤ n) (length : J ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (letters : ∀ i ∈ s₀, Y i ∈ C^l₀)
    (len : ((l₀+l₀)+(l₀+l₀))*m^H*(1+4^(2*(separationIndex H+1)))^J ≤ R)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) <
      invPower n (K*2^h) ^ (separationIndex H+1+(separationIndex H+2)*(2*(separationIndex H+1)*J)))
    (cover : ∀ U ∈ C^R, ∃ Z ∈ F, ‖op U - Z‖ ≤ ε)
    (size : F.card ≤ N^J) (np : 1 ≤ N) (jp : 0 < J)
    (ne : s₀.Nonempty) (tight : Tight s₀ Y (invPower n K)) :
    ∃ b, Shrink s₀ b ((N^(H*m)*2^(j*finrank ℝ E))^h) ∧
      Tight b Y (4*invPower n (K*2^h)) := by
  obtain ⟨i,x⟩ := ne
  obtain ⟨D,sub,dist,mesh⟩ :=
    ud.net (s₀.image Y) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (invPower_pos big (K*2^h)).le)
  have into : s₀.image Y ⊆ C^l₀ := image_subset_iff.mpr letters
  have count := local_pack big dim low ks slots width gain kn words dyad enough step length
    one sym (subset_trans sub into) len scale cover size np jp (letters i x)
    (by
      intro Z z
      obtain ⟨a,h₁,rfl⟩ := mem_image.mp (sub z)
      exact tight a h₁ i x) dist
  obtain ⟨b,sh,W,_,near⟩ := large_record
    (p := fun a Z => ud (Y a) Z ≤ 2*invPower n (K*2^h)) (c := D)
    ⟨i,x⟩ (fun a ha => mesh _ (mem_image_of_mem Y ha))
  refine ⟨b,⟨sh.1,sh.2.1,sh.2.2.trans (Nat.mul_le_mul_right _ count)⟩,?_⟩
  intro a ha b' hb
  have aux := (ud.tri (Y a) W (Y b')).trans
    (add_le_add (near a ha) ((ud.symm W _).trans_le (near b' hb)))
  exact aux.trans_eq (by ring)

end BGT.Gap.Power.Rotations.ShortProbes
