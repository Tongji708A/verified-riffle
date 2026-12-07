import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
Upstream authenticated onion rounds (Riffle).

Round 0 fixes a bijection `π` from each client to a pseudonym slot. Rounds
`1..E` reuse that slot. Mandatory fixed-rate sending (real traffic padded with
dummies) keeps the active set size `N` the same on every round. Each hop peels
one symmetric key, and a nonzero MAC residual accuses a tampered ciphertext.
-/

namespace VerifiedRiffle.UpstreamAuthenticatedOnion

/-- A fixed injective pseudonym map preserves the size of a client batch. -/
theorem bijective_pseudonym_map_preserves_batch_size
    (Clients : Finset ℕ) {pi : ℕ → ℕ} (hpi : Function.Injective pi) :
    (Clients.image pi).card = Clients.card :=
  Finset.card_image_of_injective Clients hpi

/-- Three symmetric onion layers peel back to the plaintext. -/
theorem three_hop_symmetric_onion_peel {G : Type} [AddCommGroup G]
    (m k1 k2 k3 : G) :
    (((m + k3) + k2) + k1) - k1 - k2 - k3 = m := by
  abel

/-- Distinct clients occupy distinct pseudonym slots. -/
theorem distinct_clients_map_to_distinct_pseudonyms
    {α β : Type} {pi : α → β} (hpi : Function.Injective pi)
    {c1 c2 : α} (hne : c1 ≠ c2) :
    pi c1 ≠ pi c2 :=
  fun heq => hne (hpi heq)

/-- Padding with `N - realSenders` dummies restores the mandatory batch size. -/
theorem mandatory_dummy_keeps_round_count_constant
    {N realSenders : ℕ} (hSend : realSenders ≤ N) :
    realSenders + (N - realSenders) = N := by
  omega

/-- A nonzero MAC key separates a tampered ciphertext from the honest one. -/
theorem tampered_upstream_mac_triggers_accusation
    {macKey ct err : ℤ} (hKey : macKey ≠ 0) (h_err : err ≠ 0) :
    macKey * (ct + err) ≠ macKey * ct := by
  intro h
  apply h_err
  have heq : ct + err = ct + 0 := by
    simpa [add_zero] using mul_left_cancel₀ hKey h
  exact add_left_cancel heq

end VerifiedRiffle.UpstreamAuthenticatedOnion
