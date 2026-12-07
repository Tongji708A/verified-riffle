import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
Riffle soundness extractor: pad reuse, static permutations, fresh pads, and jamming.

A client that reuses one PRG pad across epochs leaks the message difference.
A static output permutation links a silent user to a silent slot.
A fresh pad still explains every candidate second message.
A nonzero jammer changes Alice's slot sum, which is why Riffle accuses.
-/

namespace VerifiedRiffle.RiffleSoundnessExtractor

/-- Reusing one pad across two epochs cancels it and leaks `m1 - m2`. -/
theorem reusing_same_prg_pad_across_epochs_leaks_message_difference
    {G : Type} [AddCommGroup G] (m1 m2 pad : G) :
    (m1 + pad) - (m2 + pad) = m1 - m2 := by
  abel

/-- Static permutation `i ↦ (i + 2) % 3`: Alice's dropout is the only silent output slot. -/
theorem silent_dropout_under_static_permutation_links_user_to_slot :
    let pi : ℕ → ℕ := fun i => (i + 2) % 3
    (({0, 1, 2} \ {1, 2} : Finset ℕ) = {0}) ∧
      ((({0, 1, 2} : Finset ℕ).image pi \ ({1, 2} : Finset ℕ).image pi) = {2}) := by
  decide

/-- A fresh second-epoch pad explains every candidate plaintext of the observed ciphertext. -/
theorem fresh_per_epoch_pad_hides_second_message
    {G : Type} [AddCommGroup G] (c1 m1 pad1 c2 m2' : G)
    (h : c1 = m1 + pad1) :
    m2' + (c2 - m2') = c2 ∧ c1 - m1 = pad1 := by
  constructor
  · abel
  · rw [h]
    abel

/-- A nonzero jam added into Alice's DC-net slot changes the reconstructed sum. -/
theorem malicious_dcnet_jammer_alters_slot_sum
    (m_Alice jam : ℤ) (hjam : jam ≠ 0) :
    m_Alice + jam ≠ m_Alice := by
  omega

end VerifiedRiffle.RiffleSoundnessExtractor
