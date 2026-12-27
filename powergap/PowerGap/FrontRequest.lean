/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEconomy

/-! Failure of the outer rotation bound forces a dense alphabet with a cover at some intermediate scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t u d i r h b m : ℕ} [FiniteDimensional ℝ F] [DecidableEq (Rot F)]
  {G : Finset (Rot F)} {C : Finset (F →L[ℝ] F)}

structure Case (G : Finset (Rot F)) (C : Finset (F →L[ℝ] F)) (l d b c : ℕ) : Prop where
  dim : finrank ℝ F ≤ d
  high : 2^b ≤ G.card
  num : C.card ≤ 2^c
  packed : Packed G
  full : CenterCover G l C

def Trouble (t r j a d : ℕ) : Prop :=
  ∃ (i u : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (G : Finset (Rot F)) (C : Finset (F →L[ℝ] F)), i < j ∧ AtScale t r i u ∧
      Case G C (2^(t^a)) (t^d) (u^(2*r)) (u^(2*r+4))

theorem trouble {a : ℕ} (big : 4 ≤ t) (pos : 0 < r) (width : 2*r+1 ≤ t)
    (many : j ≤ t) (room : a+j+2 ≤ h) (endpt : d < r+j)
    (bad : ¬ RotationPacking (2^(t^h)) (t^d) (2^(t^(2*r)))) :
    Trouble t r j (a+j+1) d := by
  by_contra hyp
  apply bad
  apply fixed_upgrade big pos width many room endpt
  intro i hi u scale F w v f e G C dim num sep apart words
  by_contra! z
  exact hyp ⟨i,u,F,w,v,f,e,G,C,hi,scale,dim,z,num,sep,apart,words⟩

theorem Case.large (a : Case G C l d b m) (pilot : CoveredProducts p n H c)
    (count : m ≤ c) (price : H ≤ 2^b) (pos : 0 < p) (len : p ≤ l) :
    n < finrank ℝ F := by
  by_contra! dim
  apply (price.trans a.high).not_gt
  apply pilot G C dim (a.num.trans (Nat.pow_le_pow_right (by decide) count)) a.packed
  intro X hx
  obtain ⟨Y,hy,y⟩ := a.full.2 _ (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,hy,y.trans (precision_shrink pos len)⟩

end Front
end BGT.Gap.Power.Rotations
