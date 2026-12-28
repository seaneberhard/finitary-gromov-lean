/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldStep

/-! Recentring at a word of the original word ball, with uniform length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable [FiniteDimensional ℝ E]
variable {S : Finset (Rot E)} {J B H K N l₀ j R h : ℕ}
variable {F : Finset (E →L[ℝ] E)}

theorem centered_step (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : 100 ≤ K) (ks : 1 ≤ k) (slots : 1+B*k ≤ m)
    (width : m ≤ n) (gain : 32*n^3 ≤ 2^k) (kn : k ≤ n)
    (words : m^H ≤ n^6) (dyad : 4*n^(12*K) ≤ 2^j)
    (enough : (j+3)*(finrank ℝ E)^2 < B^H)
    (step : 2*(separationIndex H+1) ≤ n) (length : J ≤ n)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (letters : S ⊆ C^l₀)
    (len : ((l₀+l₀)+(l₀+l₀))*m^H*(1+4^(2*(separationIndex H+1)))^J ≤ R)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) <
      invPower n K ^ (separationIndex H+1+(separationIndex H+2)*(2*(separationIndex H+1)*J)))
    (cover : ∀ U ∈ C^R, ∃ Y ∈ F, ‖op U - Y‖ ≤ ε)
    (size : F.card ≤ N^J) (np : 1 ≤ N) (jp : 0 < J)
    (v : V ∈ C^l₀) (close : ∀ U ∈ S, ud U V ≤ invPower n K)
    (sep : UDSeparated S (invPower n (2*K))) :
    S.card ≤ N^(H*m)*2^(j*finrank ℝ E) := by
  let D := S.image (fun X => V⁻¹*X)
  have sub : D ⊆ C^(l₀+l₀) := by
    intro X x
    obtain ⟨U,u,rfl⟩ := mem_image.mp x
    exact sym_word_mul (sym_word_inv sym v) (letters u)
  have near : ∀ X ∈ D, ud X 1 ≤ invPower n K := by
    intro X x
    obtain ⟨U,u,rfl⟩ := mem_image.mp x
    rw [ud.unit_rel, ud.symm]
    exact close U u
  have dist : UDSeparated D (invPower n (2*K)) := by
    intro X x Y y ne
    obtain ⟨U,u,rfl⟩ := mem_image.mp x
    obtain ⟨W,w,rfl⟩ := mem_image.mp y
    rw [ud.left]
    exact sep U u W w (fun eq => ne (congrArg _ eq))
  have count : D.card = S.card :=
    card_image_of_injective S (fun _ _ x => mul_left_cancel x)
  rw [← count]
  exact local_step big dim low ks slots width gain kn words dyad enough step length
    one sym sub len scale cover size np jp near dist

end BGT.Gap.Power.Rotations.ShortProbes
