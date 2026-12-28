/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldTree

/-! Concrete tolerances for every level of the commutation tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable {B H L T i j : ℕ}

def level (T i : ℕ) := T^(12^i)
def base (T : ℕ) := ((T:ℝ)^2)⁻¹
def fine (T H : ℕ) := (tolerance (level T) H)^2

theorem level_ge (tp : 1 ≤ T) (i : ℕ) : T ≤ level T i :=
  le_self_pow₀ tp (by positivity)

theorem tolerance_mono (tp : 1 ≤ T) (l : i ≤ j) :
    tolerance (level T) j ≤ tolerance (level T) i := by
  have h : level T i ≤ level T j :=
    Nat.pow_le_pow_right tp (Nat.pow_le_pow_right (by decide) l)
  have hp := tp.trans (level_ge tp i)
  unfold tolerance
  gcongr

theorem tolerance_step (T i : ℕ) : tolerance (level T) (i+1) = ((level T i:ℝ)^24)⁻¹ := by
  unfold tolerance level
  rw [pow_succ (12:ℕ) i, pow_mul T, Nat.cast_pow, ← pow_mul]

theorem set_schedule (big : 4096 ≤ T) (nt : n ≤ T) (ks : 1 ≤ k)
    (slots : 1+B*k ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^k) (kt : k ≤ T)
    (space : (m^H)^2*L ≤ T^2) :
    Schedule n B H k m (level T) (base T) (L*fine T H) (fine T H) := by
  have tp : 1 ≤ T := by omega
  have mp : 1 ≤ m := (Nat.le_add_right _ _).trans slots
  have d : base T ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by exact_mod_cast tp : (1:ℝ) ≤ T))
  have q : 0 ≤ tolerance (level T) H := by unfold tolerance; positivity
  have first : tolerance (level T) 0 = base T := by simp [tolerance,level,base]
  have last : tolerance (level T) H ≤ base T := (tolerance_mono tp (Nat.zero_le H)).trans_eq first
  have fp : 0 ≤ fine T H := sq_nonneg _
  refine ⟨ks,slots,width,gain,by positivity, first.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [fine,sq]
    exact (mul_le_of_le_one_right q (last.trans d)).trans (tolerance_mono tp hi)
  · intro i _
    exact big.trans (level_ge tp i)
  · intro i _
    exact nt.trans (level_ge tp i)
  · intro i _
    exact kt.trans (level_ge tp i)
  · intro i hi
    have b : (m:ℝ)^i ≤ (m:ℝ)^H := by exact_mod_cast Nat.pow_le_pow_right mp hi.le
    have a : ((m:ℝ)^i)^2*L ≤ (level T H:ℝ)^2 := by
      calc
        _ ≤ ((m:ℝ)^H)^2*L := by gcongr
        _ ≤ (T:ℝ)^2 := by exact_mod_cast space
        _ ≤ _ := by gcongr; exact level_ge tp H
    have p := tp.trans (level_ge tp H)
    rw [← tolerance_step]
    apply le_trans _ (tolerance_mono tp hi)
    calc
      _ = ((m:ℝ)^i)^2*L*fine T H := by ring
      _ ≤ (level T H:ℝ)^2*fine T H := mul_le_mul_of_nonneg_right a fp
      _ = _ := by unfold fine tolerance; field_simp
  · intro i _
    exact (tolerance_step T i).le

theorem test_room (big : 4096 ≤ T) (count : 4*B^H ≤ T) (dyad : 4*T ≤ 2^j) :
    2*((B^H:ℕ):ℝ)*base T + 2*((2:ℝ)^j)⁻¹ ≤ (T:ℝ)⁻¹ := by
  have p : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have c : 4*((B^H:ℕ):ℝ) ≤ T := by exact_mod_cast count
  have d : 4*(T:ℝ) ≤ 2^j := by exact_mod_cast dyad
  have a : 2*((B^H:ℕ):ℝ)*base T ≤ (T:ℝ)⁻¹/2 := by
    unfold base
    field_simp
    linarith only [c]
  have b : 2*((2:ℝ)^j)⁻¹ ≤ (T:ℝ)⁻¹/2 := by
    field_simp
    linarith only [d]
  linarith only [a,b]

end BGT.Gap.Power.Rotations.ShortProbes
