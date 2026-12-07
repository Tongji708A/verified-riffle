import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Hybrid verifiable-shuffle amortization.

`everyRoundZKCost` charges a full verifiable-shuffle proof on every round.
`riffleEpochCost` is the Riffle (Kwon, Lazar, Devadas, Ford, PoPETs 2016) shape:
one setup proof plus a cheap symmetric cost on each data round of the epoch.
-/

namespace VerifiedRiffle.HybridShuffleAmortization

/-- Per-round verifiable shuffle: `E` rounds each costing `cZK`. -/
def everyRoundZKCost (E cZK : ℕ) : ℕ :=
  E * cZK

/-- One setup proof plus `E` symmetric data rounds. -/
def riffleEpochCost (E cZK cSym : ℕ) : ℕ :=
  cZK + E * cSym

/-- From two rounds onward, Riffle is strictly cheaper when a data round costs
less than half a verifiable-shuffle proof. `cSym < cZK` alone is not enough at
`E = 2`. -/
theorem riffle_strictly_cheaper_from_two_rounds
    {E cZK cSym : ℕ} (hSym : cSym < cZK) (hHalf : 2 * cSym < cZK) (hE : 2 ≤ E) :
    riffleEpochCost E cZK cSym < everyRoundZKCost E cZK := by
  unfold riffleEpochCost everyRoundZKCost
  have hcSym : cSym ≤ cZK := Nat.le_of_lt hSym
  have hgap : cZK < 2 * (cZK - cSym) := by
    have hdist : 2 * (cZK - cSym) = 2 * cZK - 2 * cSym :=
      Nat.mul_sub_left_distrib 2 cZK cSym
    have hle : 2 * cSym ≤ 2 * cZK := Nat.mul_le_mul_left 2 hcSym
    omega
  have hmono : 2 * (cZK - cSym) ≤ E * (cZK - cSym) :=
    Nat.mul_le_mul_right (cZK - cSym) hE
  have hbig : cZK < E * (cZK - cSym) := Nat.lt_of_lt_of_le hgap hmono
  have hrewrite : E * (cZK - cSym) = E * cZK - E * cSym :=
    Nat.mul_sub_left_distrib E cZK cSym
  have hsub : cZK < E * cZK - E * cSym := by
    rw [← hrewrite]
    exact hbig
  exact Nat.add_lt_of_lt_sub hsub

/-- Concrete 100-round epoch: `1200` vs `100000` time units (`83.3×`). -/
theorem concrete_100_round_epoch_speedup :
    riffleEpochCost 100 1000 2 < everyRoundZKCost 100 1000 := by
  decide

/-- Adding one data round increases the Riffle epoch cost by exactly `cSym`. -/
theorem amortized_marginal_cost_approaches_cSym (E cZK cSym : ℕ) :
    riffleEpochCost (E + 1) cZK cSym - riffleEpochCost E cZK cSym = cSym := by
  unfold riffleEpochCost
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact Nat.add_sub_cancel_left (cZK + E * cSym) cSym

/-- An epoch with no data rounds still pays the one-time setup proof. -/
theorem single_round_epoch_overhead (cZK cSym : ℕ) :
    riffleEpochCost 0 cZK cSym = cZK := by
  unfold riffleEpochCost
  simp

/-- Integer savings grow with the epoch. Nat subtraction truncates while the
setup proof still dominates, so the comparison is in `ℤ`. -/
theorem longer_epoch_saves_more_compute
    {E1 E2 cZK cSym : ℕ} (hSym : cSym < cZK) (hE : 1 ≤ E1) (hE12 : E1 < E2) :
    (everyRoundZKCost E1 cZK : ℤ) - (riffleEpochCost E1 cZK cSym : ℤ) <
      (everyRoundZKCost E2 cZK : ℤ) - (riffleEpochCost E2 cZK cSym : ℤ) := by
  unfold everyRoundZKCost riffleEpochCost
  simp only [Nat.cast_add, Nat.cast_mul]
  have hEcast : (1 : ℤ) ≤ (E1 : ℤ) := by exact_mod_cast hE
  have hElt : (E1 : ℤ) < (E2 : ℤ) := by exact_mod_cast hE12
  have hgap : (cSym : ℤ) < (cZK : ℤ) := by exact_mod_cast hSym
  apply lt_of_sub_pos
  ring_nf
  nlinarith

end VerifiedRiffle.HybridShuffleAmortization
