/- Growth project. Integer indices for the uniform induction. Apache-2.0. -/
module
public import Init

/-!
The integers used for subdivision and two abstract descents.
UniformAssemble supplies the starting cover and the step for the iteration.
-/
@[expose] public section

namespace Growth.Uniform

set_option maxHeartbeats 850000

/-- The current length unit, the old dimension and the new dimension. -/
def E (v : Nat) := 220000*v
def old (u v : Nat) := 660000*v - 440000*u
def nextDim (u v : Nat) := 660000*v - 220000*u
def fast (u v : Nat) := 220000*v - 60000*u
def flex (v j : Nat) := (30*j-220000*v)/22-440*v

variable {u v j e g : Nat}

/-- A positive slack in both parts of the estimate inherited from the preceding ratio. -/
def Fits (u v e j g : Nat) : Prop :=
  (e+1000*u-j)*E v ≤ (E v-10000*u)*old u v ∧
  (e+1000*u-j)*(old u v+E v) ≤ (e+E v-g-1000*u)*old u v

theorem half (h : 8*u ≤ v) :
    nextDim u (2*v) = 2*(nextDim u v)+220000*u ∧
    old u (2*v) = 2*nextDim u v ∧ nextDim u v+220000*u = 3*E v := by
  unfold old nextDim E
  omega

theorem slack_id (E b j : Int) :
    22*((4*E-2*b)*j-b*E) - (3*E-2*b)*(30*j-E) =
    (E-8*b)*(3*E-2*j) := by
  grind

theorem peak_id (E b : Int) :
    (4*E-2*b)*(3*E)-4*b*E-(3*E-2*b)*(4*E-b) =
    b*(E-2*b) := by
  grind

theorem flex_bound (h : 8*u ≤ v)
    (lo : 57200*v ≤ j) (hi : j ≤ 165000*v) :
    flex v j+3000*u ≤ E v ∧
    22*(flex v j+3000*u)+E v ≤ 30*j ∧
    2*max (88000*v) (j+880*v)+200*u ≤ flex v j+118800*v ∧
    40000*v ≤ flex v j := by
  unfold flex E
  omega

private theorem inherited (h : 8*u ≤ v) (upper : e ≤ nextDim u v)
    (lo : 57200*v ≤ j) (jhi : j ≤ e) (gh : g+3000*u ≤ E v)
    (s : ((old u v + E v : Nat):Int)*j ≥
        (220000*(u:Int))*(E v:Int) + (old u v:Int)*((g:Int)+3000*u)) :
    Fits u v e j g := by
  have ord : old u v + 440000*u = 3*E v := by unfold old E;omega
  have low : E v ≤ old u v := by unfold E old;omega
  have cap : e+220000*u ≤ 3*E v := by unfold E;unfold nextDim at upper;omega
  have bound : 10000*u ≤ E v := by unfold E; omega
  have ex : e+1000*u-j+30000*u ≤ old u v := by unfold E at *; omega
  constructor
  · have lhs := Nat.mul_le_mul_right (E v) ex
    rw [Nat.add_mul] at lhs
    have m : 10000*u*old u v ≤ 30000*u*E v := by
      refine Nat.le_trans (Nat.mul_le_mul_left (10000*u) (by omega : old u v ≤ 3*E v)) ?_
      exact Nat.le_of_eq (by grind)
    have r := Nat.sub_add_cancel bound
    have b := congrArg (fun n => n*old u v) r
    change (E v-10000*u+10000*u)*old u v=E v*old u v at b
    rw [Nat.add_mul,Nat.mul_comm (E v)] at b
    omega
  · have diff : e ≤ old u v+220000*u := by omega
    have b := Nat.mul_le_mul_right (E v) diff
    have c := Nat.mul_le_mul_left (1000*u) low
    rw [Nat.add_mul] at b
    rw [Int.natCast_add,Int.add_mul,Int.mul_add] at s
    have b' : old u v * j + E v*j ≥ (220000*u)*E v + (old u v*g+old u v*(3000*u)) := by
      apply Int.ofNat_le.mp
      simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
      omega
    have l1 := congrArg (fun n => n*(old u v+E v)) (Nat.sub_add_cancel (by omega : j ≤ e+1000*u))
    have l2 := congrArg (fun n => n*old u v) (show e+E v-g-1000*u+(g+1000*u)=e+E v by omega)
    simp only [Nat.add_mul,Nat.mul_add] at l1 l2
    have eq : old u v*(3000*u) = 3*(1000*u*old u v) := by grind
    rw [eq,Nat.mul_comm _ g,Nat.mul_comm _ j,Nat.mul_comm (E v) j] at b'
    rw [Nat.mul_comm (E v)] at l2
    rw [Nat.mul_add]
    omega

private theorem ratio_flex (E b j y : Int)
    (hp : 8*b ≤ E) (large : 3*E ≥ 2*j) (d : 0 ≤ 3*E-2*b)
    (fit : 22*y + E ≤ 30*j) :
    (4*E-2*b)*j ≥ b*E+(3*E-2*b)*y := by
  have a := slack_id E b j
  have p := Int.mul_nonneg (show 0 ≤ E-8*b by omega) (show 0 ≤ 3*E-2*j by omega)
  have w := Int.mul_le_mul_of_nonneg_left (show 22*y ≤ 30*j-E by omega) d
  rw [← Int.mul_assoc,Int.mul_comm (3*E-2*b) 22,Int.mul_assoc] at w
  omega

private theorem ratio_peak (E b j y : Int)
    (hp : 8*b ≤ E) (pp : 0 ≤ b)
    (h : 4*j=3*E) (w : 4*y≤4*E-b) :
    (4*E-2*b)*j ≥ b*E+(3*E-2*b)*y := by
  have a := peak_id E b
  have p := Int.mul_nonneg pp (show 0 ≤ E-2*b by omega)
  have z := Int.mul_le_mul_of_nonneg_left w (by omega : 0 ≤ 3*E-2*b)
  rw [← Int.mul_assoc,Int.mul_comm (3*E-2*b) 4,Int.mul_assoc] at z
  rw [show (4*E-2*b)*(3*E)=(4*E-2*b)*(4*j) by rw [h]] at a
  rw [← Int.mul_assoc,Int.mul_comm (4*E-2*b) 4,Int.mul_assoc 4 (4*E-2*b) j,
      Int.mul_assoc 4 b] at a
  omega

theorem all_flex (h : 8*u ≤ v) (cap : e ≤ nextDim u v) (base : 550000*v ≤ e)
    (lo : 57200*v ≤ j) (hi : j ≤ 165000*v)
    (rate : g ≤ flex v j) : Fits u v e j g := by
  have f := flex_bound h lo hi
  apply inherited h cap lo (by omega) (by omega)
  have w : ((old u v:Nat):Int) = 3*↑(E v) - 2*(220000*(u:Int)) := by unfold E old;omega
  have a := ratio_flex (E v) (220000*(u:Int)) j ((g:Int)+3000*u)
    (by unfold E;omega) (by unfold E;omega) (by omega) (by omega)
  rw [Int.natCast_add,w,show 3*↑(E v)-2*(220000*(u:Int)) + ↑(E v) =
      4*↑(E v)-2*(220000*(u:Int)) by omega]
  exact a

theorem all_fast (h : 8*u ≤ v) (cap : e ≤ nextDim u v) (base : 550000*v ≤ e) :
    Fits u v e (165000*v) (fast u v) := by
  apply inherited h cap (by omega) (by omega) (by unfold fast E;omega)
  have w : ((old u v:Nat):Int) = 3*↑(E v) - 2*(220000*(u:Int)) := by unfold E old;omega
  have p := ratio_peak (E v) (220000*(u:Int)) (165000*v:Nat) ((fast u v:Int)+3000*u)
    (by unfold E;omega) (by omega) (by unfold E;omega) (by unfold E fast;omega)
  rw [Int.natCast_add,w,show 3*↑(E v)-2*(220000*(u:Int)) + ↑(E v) =
      4*↑(E v)-2*(220000*(u:Int)) by omega]
  exact p

def feasible (u v k o w m : Nat) : Prop :=
  2*k+100*u ≤ w+m ∧
  2*min k o+100*u ≤ 91080*v+m ∧
  4*min k (37400*v)+300*u ≤ 122540*v+m ∧
  (m=0 ∨ 400*u ≤ m)

def reduce (u k : Nat) := if k ≤ 1500*u then 0 else k-1000*u

variable {k o w cap : Nat}

theorem step_peak (p : 0 < u) (h : 8*u ≤ v)
    (hk : k + 105600*u ≤ E v) :
    feasible u v k (82500*v) (fast u v) (reduce u k) := by
  unfold feasible reduce fast
  unfold E at hk
  split <;> omega

theorem step_late (h : 8*u ≤ v)
    (hk : k ≤ 118800*v) :
    feasible u v k (48950*v) (122540*v) (reduce u k) := by
  unfold feasible reduce
  split <;> omega

/-- The premise says that any signal at k forces another positive
    signal at m, for every admissible m including zero. -/
def Propagates (u v o w cap : Nat) (P : Nat → Prop) : Prop :=
  ∀ k, k ≤ cap → P k → ∀ m, m ≤ cap → (m = 0 ∨ m+1000*u ≤ k) → feasible u v k o w m → 0 < m ∧ P m

private theorem extinct (p : 0 < u) {P : Nat → Prop}
    (move : Propagates u v o w cap P)
    (small : ∀ k, k ≤ cap → feasible u v k o w (reduce u k))
    (hk : k ≤ cap) : ¬ P k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    have step : reduce u k = 0 ∨ reduce u k+1000*u ≤ k := by
      unfold reduce
      split <;> omega
    have q := move k hk h (reduce u k) (by omega) step (small k hk)
    exact ih (reduce u k) (by omega) (by omega) q.2

theorem peak_descent (p : 0 < u) (h : 8*u ≤ v) {P : Nat → Prop}
    (move : Propagates u v (82500*v) (fast u v) (E v-105600*u) P)
    (hk : k+105600*u ≤ E v) : ¬ P k := by
  apply extinct p move _ (by omega)
  intro a ha
  apply step_peak p h
  unfold E at *
  omega

theorem late_descent (p : 0 < u) (h : 8*u ≤ v) {P : Nat → Prop}
    (move : Propagates u v (48950*v) (122540*v) (118800*v) P)
    (hk : k ≤ 118800*v) : ¬ P k :=
  extinct p move (fun _ ha => step_late h ha) hk

theorem fixed (p : 0 < u) (h : 8*u ≤ v) (top : e ≤ nextDim u v)
    (lower : 550000*v ≤ e) :
    Fits u v e (74800*v) (91080*v) ∧
    Fits u v e (97900*v) (122540*v) ∧
    4*(59400*v)+300*u ≤ 122540*v+118800*v ∧
    97900*v+118800*v+500*u ≤ E v ∧
    57200*v+880*v+1 ≤ 59400*v ∧
    165000*v+100*u ≤ 2*(88000*v) := by
  unfold E
  refine ⟨all_flex h top lower (by omega) (by omega) ?_,
    all_flex h top lower (by omega) (by omega) ?_, ?_⟩ <;>
    first | omega | (unfold flex; omega)

/-- A version allowing the length label to increase by four in each step. -/
def AtLengths (u v o w cap start : Nat) (P : Nat → Nat → Prop) : Prop :=
  ∀ a k, a ≤ start+880*u → k ≤ cap → P a k →
    ∀ m, m ≤ cap → feasible u v k o w m → 0 < m ∧ P (a+4) m

theorem small_cycle (p : 0 < u) (moderate : v ≤ u*u) {P : Nat → Nat → Prop}
    {start : Nat} (budget : cap ≤ E v)
    (move : AtLengths u v o w cap start P)
    (small : ∀ k, k ≤ cap → feasible u v k o w (reduce u k))
    (hk : k ≤ cap) : ¬ P start k := by
  let S := fun k => ∃ a, a*(1000*u)+4*k ≤ start*(1000*u)+880000*v ∧ P a k
  have ready : Propagates u v o w cap S := by
    intro k hk' h m hm drop step
    obtain ⟨a,hb,hp⟩ := h
    have within : a ≤ start+880*u := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000*u by omega)
      have exactTotal : (start+880*u)*(1000*u)=start*(1000*u)+880000*(u*u) := by grind
      omega
    have hp' := move a k within hk' hp m hm step
    refine ⟨hp'.1,a+4,?_,hp'.2⟩
    rw [Nat.add_mul]
    omega
  intro x
  exact extinct p ready small hk ⟨start,by unfold E at budget;omega,x⟩

theorem initial_impossible (p : 0 < u) (h : 8*u ≤ v) (moderate : v ≤ u*u)
    {P : Nat → Nat → Prop} {start : Nat}
    (move : AtLengths u v (82500*v) (fast u v) (E v-105600*u) start P)
    (hk : k+105600*u ≤ E v) : ¬ P start k := by
  apply small_cycle p moderate (by omega) move _ (by omega)
  intro a ha
  apply step_peak p h
  omega

theorem late_impossible (p : 0 < u) (h : 8*u ≤ v) (moderate : v ≤ u*u)
    {P : Nat → Nat → Prop} {start : Nat}
    (move : AtLengths u v (48950*v) (122540*v) (118800*v) start P)
    (hk : k ≤ 118800*v) : ¬ P start k :=
  small_cycle p moderate (by unfold E; omega) move (fun _ ha => step_late h ha) hk

def rowMin (u e : Nat) := e-160*u
def rowRank (u e : Nat) := e-360*u
def exponent (u v : Nat) := E v-1360*u
def firstDim (u v e : Nat) := e-E v+4000*u
def secondDim (u v e : Nat) := e-2*E v+8000*u
def cut (u v : Nat) := 110000*v-22000*u

theorem rank_slots (p : 0 < u) (h : 8*u ≤ v) (top : e ≤ nextDim u v)
    (lower : 550000*v ≤ e) :
    rowRank u e + 200*u = rowMin u e ∧
    rowRank u e-firstDim u v e+3000*u = exponent u v ∧
    firstDim u v e + 2*cut u v + 30000*u < rowMin u e ∧
    firstDim u v e + 100000*u < 4*cut u v ∧
    secondDim u v e + firstDim u v e + 500*u + 100000*u < rowMin u e ∧
    2*firstDim u v e + 100000*u < rowMin u e + (E v-3000*u) ∧
    e+100*u < min (E v-3800*u + firstDim u v e-10*u)
      (min (2*(E v-3800*u)+secondDim u v e) (3*(E v-3800*u))) := by
  unfold rowMin rowRank firstDim secondDim cut exponent E
  unfold nextDim at top
  omega

theorem moments (p : 0 < u) (h : 8*u ≤ v) (lower : 550000*v ≤ e) :
    99000*v+1000*u ≤ firstDim u v e ∧
    99000*v+101200*v+10000*u < E v ∧
    2*(E v-3000*u)+1000*u < 100000*v+rowMin u e ∧
    2*(99000*v) < rowMin u e ∧
    97900*v+1000*u < 99000*v ∧
    99000*v+1000*u < 100000*v ∧ 100000*v+1000*u < 101200*v := by
  unfold firstDim rowMin E
  omega

def angular (u v : Nat) := E v-3000*u
def detect (u v : Nat) := E v-106000*u
def orderJet (v : Nat) := 209000*v

theorem signals (p : 0 < u) (h : 8*u ≤ v) (upper : e ≤ nextDim u v)
    (lower : 550000*v ≤ e) :
    2+(44000*v+165000*v+19) ≤ angular u v ∧
    angular u v ≤ e ∧ e < angular u v + 2*detect u v ∧
    3+angular u v ≤ 198000*v+44000*v ∧
    198000*v < 206800*v ∧ 206800*v+1000*u ≤ exponent u v ∧
    angular u v+4+2000*u ≤ E v ∧
    detect u v+3+105600*u ≤ E v ∧
    2+(100*u+97900*v+19) ≤ 97900*v+300*u ∧
    97900*v+300*u+4+118800*v+500*u ≤ E v := by
  unfold angular detect exponent E
  unfold nextDim at upper
  omega

theorem renewal (p : 0 < u) (h : 8*u ≤ v) (lower : 550000*v ≤ e) :
    4*(41250*v)=165000*v ∧
    5*(41250*v)+500*u < orderJet v ∧
    orderJet v+1000*u < rowMin u e ∧
    orderJet v+10000*u ≤ exponent u v-2000*u ∧
    1000*u+500*u < 10000*u ∧
    (1000*u+100*u) + (E v - 105600*u) + 2000*u < E v := by
  unfold orderJet exponent rowMin E
  omega

/-- Use the old conclusion directly, allowing a fixed precision index
of 512. All arguments of the old estimates are rounded upwards. -/
def cash (u v e g : Nat) := e+E v-g-500*u
def narrow (u e j : Nat) := e+100*u-j
def Z (u v : Nat) := old u v + E v

theorem actual_grid (p : 10 ≤ u) (h : 8*u ≤ v)
    (base : 550000*v ≤ e) (hi : j ≤ 165000*v)
    (gain : g+3000*u ≤ E v) (fit : Fits u v e j g) (i : Nat) :
    1 ≤ narrow u e j ∧
    (narrow u e j+1)*E v ≤ (E v-10000*u)*old u v ∧
    (narrow u e j+1)*(Z u v+512) ≤ old u v*cash u v e g ∧
    (cash u v e g+4*i+7)*Z u v ≤ (Z u v+512)*(cash u v e g+4*i) ∧
    g+500*u+cash u v e g = e+E v := by
  have a : 1 ≤ narrow u e j ∧ narrow u e j+1 ≤ e+1000*u-j := by
    unfold narrow
    omega
  have b : old u v ≤ 3*E v ∧ E v ≤ old u v := by unfold old E;omega
  have c : E v ≤ cash u v e g := by unfold cash E;unfold E at gain;omega
  have d : e+E v-g-1000*u+500*u=cash u v e g := by unfold cash;omega
  have pos : 0 < E v := by unfold E;omega
  obtain ⟨y,z⟩ := fit
  have dim : e+1000*u-j ≤ old u v := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_comm (old u v)]
    exact Nat.le_trans y (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine ⟨a.1,Nat.le_trans (Nat.mul_le_mul_right _ a.2) y,?_,?_,by unfold cash;omega⟩
  · have z₁ := Nat.mul_le_mul_right (Z u v) a.2
    have z₂ := Nat.mul_le_mul_left (old u v) (show 512 ≤ 500*u by omega)
    have eq := congrArg (fun n => n*old u v) d
    change (e+E v-g-1000*u+500*u)*old u v=cash u v e g*old u v at eq
    rw [Nat.add_mul,Nat.mul_comm (500*u),Nat.mul_comm (cash _ _ _ _)] at eq
    rw [Nat.mul_add]
    unfold Z at *
    omega
  · rw [Nat.add_mul,Nat.add_mul (Z _ _) 512,Nat.mul_comm (Z _ _)]
    unfold Z
    omega

/-- Dimension for the free summands in the subdivision. -/
def free (u v : Nat) := old u v - 6000*u
def toll (u v : Nat) := E v - 1800*u
def height (u v : Nat) := E v - 1100*u

theorem at_bottom (p : 10 ≤ u) (h : 8*u ≤ v) :
    (free u v+1)*E v ≤ old u v*toll u v ∧
    (free u v+1)*(Z u v+512) ≤ old u v*(free u v+toll u v+4) ∧
    (free u v+toll u v+5)*Z u v ≤ (Z u v+512)*(free u v+toll u v) ∧
    570000*v < free u v-360*u ∧
    toll u v+10 ≤ height u v ∧
    exponent u v+200*u ≤ height u v ∧
    free u v+(toll u v+1)+(nextDim u v-(free u v-400*u))+10 ≤
      nextDim u v+(E v-100*u) := by
  have b : old u v ≤ 3*E v ∧ E v ≤ old u v := by unfold old E;omega
  have y : free u v + 6000*u = old u v := by unfold free old;omega
  have z : toll u v + 1800*u = E v := by unfold toll E;omega
  have f := Nat.mul_le_mul_left (1800*u) b.1
  rw [← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc 3] at f
  have l := congrArg (fun n => n*E v) y
  change (free u v+6000*u)*E v=old u v*E v at l
  rw [Nat.add_mul, Nat.mul_assoc 6000] at l
  have r := congrArg (fun n => old u v*n) z
  change old u v*(toll u v+1800*u)=old u v*E v at r
  rw [Nat.mul_add,Nat.mul_comm _ (1800*u)] at r
  have a := Nat.mul_le_mul_right (E v) p
  rw [Nat.mul_assoc 1800 u (E v)] at f
  have k : (free u v+1)*E v ≤ old u v*toll u v := by rw [Nat.add_mul,Nat.one_mul];omega
  refine ⟨k,?_,?_,?_⟩
  · unfold Z
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,
        Nat.add_mul (free u v) 1,Nat.one_mul,Nat.mul_comm (free u v) (old u v)]
    have k₁ : (free u v+1)*E v+1550*E v ≤ old u v*toll u v := by
      rw [Nat.add_mul,Nat.one_mul];omega

    omega
  · rw [Nat.add_mul,Nat.add_mul (Z _ _) 512,Nat.mul_comm (Z _ _)]
    unfold Z
    omega
  · unfold free toll exponent height nextDim old E
    omega

/-- The coarser cover may use row C3. Its length exponent gives a
strict margin even when the dimension exponent tends to three. -/
theorem coarse (p : 100 ≤ u) (h : 8*u ≤ v) :
    1000*(nextDim u v) ≤ (221*v)*2999941 ∧
    (221*v+1)*988100 ≤ 1000*(E v-1) ∧
    (221*v+1)*5064004 ≤ 1000*(1120000*v) ∧
    (nextDim u v+E v+513)*5063958 ≤ (nextDim u v+E v)*5064004 ∧
    1120000*v < 2*(nextDim u v+E v) ∧
    1120000*v+1000*u < 2*(570000*v) := by
  unfold nextDim E
  omega

def row (u v i : Nat) := free u v + 100*u*i
def splitAt (u v i : Nat) := exponent u v+30*u+170*i

theorem rows (h : 8*u ≤ v) :
    row u v 0=free u v ∧ row u v 2260=nextDim u v := by
  unfold row free old nextDim
  omega

theorem one_row (p : 50000 ≤ u) (h : 8*u ≤ v) (i : Nat) (a : i < 2260) :
    570000*v < rowRank u (row u v i) ∧
    row u v i + 100*u = row u v (i+1) ∧
    rowMin u (row u v (i+1)) + 60*u = row u v i ∧
    550000*v ≤ rowMin u (row u v i) ∧
    row u v (i+1) ≤ nextDim u v ∧
    splitAt u v i+170=splitAt u v (i+1) ∧
    exponent u v+20*u < splitAt u v i ∧
    height u v+100*u < splitAt u v i+360*u ∧
    splitAt u v (i+1)+360*u+900*u < E v := by
  have w := Nat.mul_le_mul_left (100*u) (show i ≤ 2259 by omega)
  rw [Nat.mul_assoc 100 u 2259,Nat.mul_comm u 2259] at w
  unfold rowMin rowRank row free old nextDim splitAt exponent height E
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- The 15/4 input, if established, can be used without any rounding
by taking v a suitable multiple. -/
theorem start_ratio (q : Nat) :
    E (8*6797*q) = 27188000*(8*55*q) ∧
    old (6797*q) (8*6797*q) = 74767000*(8*55*q) := by
  unfold E old
  omega

theorem fixed_unit (h : 8*(2*u) ≤ v) :
    old u v = nextDim (2*u) v ∧
    old u v+440000*u=3*E v ∧
    nextDim u v+220000*u=3*E v := by
  unfold old nextDim E
  omega

/-- The auxiliary base a is chosen least such that
d ≤ a^2011799 * t^(98200*v). The first two inequalities place log_t a
between v/4 and 7v/25, by integer comparisons. -/
theorem spreading (p : 50000 ≤ u) (h : 8*u ≤ v)
    (lower : free u v-160*u ≤ e) (upper : e ≤ nextDim u v) :
    2011799*v+4*(98200*v) < 4*e ∧
    25*(e+1) ≤ 7*2011799*v+25*(98200*v) ∧
    488201*v > 4*(98200*v) ∧
    7*288201*v < 25*(98200*v-1) ∧
    7*518560*v < 25*(exponent u v-1000*u) ∧
    25*(97900*v+7)+7*v < 25*(98199*v) ∧
    25*(98199*v+1)+14*v ≤ 25*(98200*v) ∧
    4*(97900*v+6) < 500000*v ∧
    4*(2*(59400*v)+1000*u) ≤ 599996*v ∧
    98200*v+1000*u < 99000*v ∧
    603000*v < e := by
  unfold free old at lower
  unfold nextDim at upper
  unfold exponent E
  omega

/-- A fixed rebase for the order bound in sampling, and a
fractional rebase for the polynomial ball. Here z is the desired
numerator in log_t a ≈ z/518560. -/
theorem sampling (p : 50000 ≤ u) (h : 8*u ≤ v) (ehi : e ≤ nextDim u v) :
    4*e ≤ 3000001*v ∧ 4*(99000*v) < 758421*v ∧
    758433*v+4*1000*u < 4*exponent u v ∧
    (exponent u v-300*u+1)*3420 < (99000*v)*518560 ∧
    518560*e < (exponent u v-300*u)*2000000 ∧
    exponent u v-400*u < exponent u v-300*u ∧
    exponent u v-300*u+1 < exponent u v-200*u := by
  unfold exponent E
  unfold nextDim at ehi
  omega

/-- Iterate the uniform step from the starting case. The property P
is abstract here and is specialized to the covering estimate in UniformBasis. -/
theorem iterate {P : Nat → Nat → Prop}
    (start : ∀ n, 0 < n → P (27188000*n) (74767000*n))
    (move : ∀ u v, 50000 ≤ u → 8*u ≤ v → v ≤ u*u →
      P (E v) (old u v) → P (E v) (nextDim u v))
    (n : Nat) (p : 50000 ≤ u) (div : 6797 ∣ u)
    (goal : v=8*(2^n*u)) (room : v ≤ u*u) :
    P (E v) (nextDim u v) := by
  have powpos : 0 < 2^n := Nat.pow_pos (by decide)
  have h : 8*u ≤ v := by
    have aa := Nat.mul_le_mul_right u powpos
    rw [Nat.one_mul] at aa
    omega
  apply move u v p h room
  induction n generalizing u with
  | zero =>
    obtain ⟨q,hq⟩ := div
    rw [Nat.pow_zero,Nat.one_mul,hq,← Nat.mul_assoc] at goal
    rw [goal,hq,(start_ratio q).1,(start_ratio q).2]
    exact start _ (by omega)
  | succ n ih =>
    have pp : 0 < 2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_assoc (2^n)] at goal
    have a : 8*(2*u) ≤ v := by
      have aa := Nat.mul_le_mul_right (2*u) pp
      rw [Nat.one_mul] at aa
      omega
    rw [(fixed_unit a).1]
    apply move _ _ (by omega) a (Nat.le_trans room (Nat.mul_le_mul (by omega) (by omega)))
    exact ih (by omega) (by obtain ⟨q,hq⟩ := div;exact ⟨2*q,by omega⟩) goal
      (Nat.le_trans room (Nat.mul_le_mul (by omega) (by omega))) pp a

theorem exact_ratio (n : Nat) (goal : v=8*(2^n*u)) :
    (8*2^n)*(E v + nextDim u v)+E v=(8*2^n)*(4*E v) := by
  have h : 8*u ≤ v := by
    have z : 0 < 2^n := Nat.pow_pos (by decide)
    have aa := Nat.mul_le_mul_right u z
    rw [Nat.one_mul] at aa
    omega
  have a := (half h).2.2
  have b : E v=(8*2^n)*(220000*u) := by unfold E; rw [goal];grind
  have d := congrArg (fun j => 8*2^n*j) a
  change (8*2^n)*(nextDim u v+220000*u)=(8*2^n)*(3*E v) at d
  rw [Nat.mul_add,← b,Nat.mul_left_comm (8*2^n) 3] at d
  rw [Nat.mul_add,Nat.mul_left_comm (8*2^n) 4]
  omega

end Growth.Uniform
