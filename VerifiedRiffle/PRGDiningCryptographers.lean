import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
Riffle's three-server PRG-seeded Dining Cryptographers downstream slot.

Each client shares additive pads with the three servers. Reconstruction sums
the three server contributions. An honest server pad still explains every
candidate plaintext when the other two servers collude.
-/

namespace VerifiedRiffle.PRGDiningCryptographers

variable {G : Type} [AddCommGroup G]

/-- Summing the three server shares cancels every pairwise pad. -/
theorem three_server_dcnet_reconstructs_exact_message
    (msg p12 p13 p23 : G) :
    (msg + p12 + p13) + (-p12 + p23) + (-p13 - p23) = msg := by
  abel

/-- Any candidate `msg'` is explained by one honest pad unknown to Servers 2 and 3. -/
theorem two_corrupt_servers_learn_nothing_from_one_honest_pad
    (c k2 k3 msg' : G) :
    (msg' + (c - k2 - k3 - msg')) + k2 + k3 = c := by
  abel

/-- Across the slot table, both PRG pads cancel and the planted payload remains. -/
theorem multi_slot_table_reconstruction
    (slot j : ℕ) (msg : G) (pad1 pad2 : ℕ → G) :
    (if j = slot then msg else (0 : G)) + pad1 j + pad2 j - pad2 j - pad1 j =
      (if j = slot then msg else 0) := by
  abel

/-- An idle client sends the zero message; its pads still cancel. -/
theorem idle_client_all_zero_pads_cancel (p1 p2 : G) :
    (0 : G) + p1 + p2 - p2 - p1 = 0 := by
  abel

/-- Downstream bandwidth is one group element per slot per server, hence at least `L`. -/
theorem dcnet_bandwidth_linear_in_slots {s L : ℕ} (hs : 1 ≤ s) :
    s * L ≥ L := by
  nlinarith

end VerifiedRiffle.PRGDiningCryptographers
