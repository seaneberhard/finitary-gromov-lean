/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Reserve
public import GrowthGap.RelativeImage
public import GrowthGap.SquareBalls

/-! Two distinct measures of growth. A homomorphic image cannot increase the
relative mass after one step of radius loss. A kernel letter gives a second,
absolute count that pays for the radius lost in repeated quotienting. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
    {S : Finset G} {D d w : ℕ} {q : G →* F} {u : ℝ}

def volume (S : Finset G) (D : ℕ) : ℝ := log (S^D).card
def mass (S : Finset G) (D : ℕ) : ℝ := 100 + volume S D - log S.card

theorem volume_nonneg (S : Finset G) (D : ℕ) : 0 ≤ volume S D :=
  log_natCast_nonneg _

omit [DecidableEq G] in
theorem pos_size (s : Alphabet S) : 0 < (S.card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨1,s.unit⟩)

theorem pos_ball (s : Alphabet S) (D : ℕ) : 0 < ((S^D).card : ℝ) :=
  pos_size (s.power D)

theorem volume_mono (s : Alphabet S) (le : d ≤ D) : volume S d ≤ volume S D :=
  log_le_log (pos_ball s d)
    (Nat.cast_le.mpr (card_le_card (pow_subset_pow_right s.unit le)))

theorem mass_mono (s : Alphabet S) (le : d ≤ D) : mass S d ≤ mass S D :=
  by unfold mass; linarith [volume_mono s le]

theorem mass_min (s : Alphabet S) (dp : 1 ≤ D) : 100 ≤ mass S D := by
  have b := volume_mono s dp
  unfold volume at b
  rw [pow_one] at b
  unfold mass volume
  linarith

theorem mass_eq (s : Alphabet S) (D : ℕ) :
    mass S D = 100 + log (((S^D).card:ℝ) / S.card) := by
  rw [log_div (pos_ball s D).ne' (pos_size s).ne',mass,volume,add_sub_assoc]

theorem mass_iff (s : Alphabet S) {v : ℝ} :
    mass S D ≤ 100 + v ↔ ((S^D).card:ℝ) ≤ exp v * S.card := by
  rw [mass_eq s,add_le_add_iff_left, log_le_iff_le_exp (div_pos (pos_ball s D) (pos_size s)),
    div_le_iff₀ (pos_size s)]

theorem strict_card (s : Alphabet S) (short : d < D)
    (miss : ¬ ∀ x ∈ gen S, x ∈ S^d) : (S^d).card < (S^D).card := by
  refine card_lt_card ⟨pow_subset_pow_right s.unit short.le,fun h => miss ?_⟩
  exact Squared.stable_ball s ((pow_subset_pow_right s.unit short).trans h)

theorem image_mass (q : G →* F) (s : Alphabet S) (step : d+1 ≤ D) :
    mass (S.image q) d ≤ mass S D := by
  have raw := image_product q (S^d) S
  rw [image_pow,← pow_succ] at raw
  have n := raw.trans (Nat.mul_le_mul_right _ (card_le_card (pow_subset_pow_right s.unit step)))
  have r : (((S.image q)^d).card:ℝ) * S.card ≤ ((S^D).card:ℝ) * (S.image q).card := by
    exact_mod_cast n
  have s' := alpha_image q s
  have b := log_le_log (mul_pos (pos_ball s' d) (pos_size s)) r
  rw [log_mul (pos_ball s' d).ne' (pos_size s).ne',
    log_mul (pos_ball s D).ne' (pos_size s').ne'] at b
  unfold mass volume
  linarith

/-- A kernel point can be much longer than one letter. -/
theorem image_half (s : Alphabet S) (step : d + w ≤ D)
    {x : G} (hx : x ∈ S^w) (hker : x ∈ q.ker) (ne : x ≠ 1) :
    ((S.image q)^d).card * 2 ≤ (S^D).card := by
  let A : Finset G := {x,1}
  have sub : A ⊆ S^w := insert_subset hx (singleton_subset_iff.mpr (one_mem_pow s.unit))
  have ker : gen A ≤ q.ker := gen_le.mpr (by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hker
    rw [mem_singleton.mp hz]
    exact q.ker.one_mem)
  have raw := image_kernel (S := S^d) q ker
  rw [image_pow,show A.card = 2 by simp [A,ne]] at raw
  apply raw.trans
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  exact s.pad (Walks.mem_power ha (sub hb)) step

theorem image_drop (s : Alphabet S) (step : d + w ≤ D)
    {x : G} (hx : x ∈ S^w) (hker : x ∈ q.ker) (ne : x ≠ 1) :
    volume (S.image q) d + log 2 ≤ volume S D := by
  have p := pos_ball (alpha_image q s) d
  unfold volume
  rw [← log_mul p.ne' (by norm_num : (2:ℝ) ≠ 0)]
  exact log_le_log (by positivity) (by exact_mod_cast image_half s step hx hker ne)

/-- Both estimates are needed. The image marking can be very large, so
absolute descent is financed by a separate upper bound on its size. -/
theorem image_reserve (s : Alphabet S) (h : Reserve D (volume S D) u)
    (step : d+w ≤ D) (drop : d+1 ≤ D) (cost : (D:ℝ) ≤ d + √D/2)
    {x : G} (hx : x ∈ S^w) (hker : x ∈ q.ker) (ne : x ≠ 1)
    (small : mass S D + log (S.image q).card ≤ √D/4) :
    Reserve d (volume (S.image q) d) u ∧ mass (S.image q) d ≤ mass S D ∧
      ((S.image q)^d).card < (S^D).card := by
  have c := image_mass q s drop
  have hh := image_half s step hx hker ne
  have pp : 0 < ((S.image q)^d).card := Nat.cast_pos.mp (pos_ball (alpha_image q s) d)
  refine ⟨h.quotient cost (image_drop s step hx hker ne) ?_,c,by omega⟩
  unfold mass at c small
  linarith

end BGT.Gap.Power
