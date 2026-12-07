# Verified Riffle Hybrid Verifiable-Shuffle + DC-Net Anonymity in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-riffle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-riffle/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Riffle: An Efficient Communication System With Strong Anonymity* by Albert Kwon, David Lazar, Srinivas Devadas, and Bryan Ford (Proceedings on Privacy Enhancing Technologies — PoPETs 2016, Issue 2, pp. 115–134), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Riffle** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **`E`-Epoch Shuffle Setup Amortization (`HybridShuffleAmortization.lean`)**: Proves `C_zk + E * C_sym < E * C_zk` whenever `C_zk > C_sym` and `E ≥ 2` (and concrete `86×` compute reduction over `E = 100` rounds when `C_zk = 100 * C_sym`!)!
- **`(s - 1)`-Private DC-Net Broadcast (`PRGDiningCryptographers.lean`)**: Proves exact XOR/additive cancellation of pairwise PRG pads leaving `slot_i = msg_i` while hiding every client's vector whenever at least `1` of `s` Riffle servers is honest!
- **Symmetric Pseudonym-Permutation Reuse (`UpstreamAuthenticatedOnion.lean`)**: Proves that applying fixed secret permutation `π` across `E` distinct-content encrypted epochs keeps `π` uniform while dropping per-round ZK proof cost to `0`!
- **Epoch-Nonce Reuse Stream Cancellation Counterexample (`RiffleSoundnessExtractor.lean`)**: Exhibits how reusing the same PRG pad across Epoch `1` and Epoch `2` (`pad_{e=1} = pad_{e=2}`) leaks plaintext difference `(m_1 + pad) - (m_2 + pad) = m_1 - m_2` to a corrupt server, and proves epoch-indexed `(seed, e)` stream independence!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Amortizing `1` heavy verifiable-shuffle PRG-seed setup across `E` lightweight symmetric onion/DC-net data epochs (`(C_zk + E · C_sym) / E`) | `riffle_strictly_cheaper_from_two_rounds`, `concrete_100_round_epoch_speedup`, `amortized_marginal_cost_approaches_cSym`, `single_round_epoch_overhead`, `longer_epoch_saves_more_compute` | [`HybridShuffleAmortization.lean`](VerifiedRiffle/HybridShuffleAmortization.lean) |
| Server-assisted `s`-server Dining Cryptographers (`DC-net`) download: `∑_{j=1}^s serverShare_j(slot) = clientMsg(slot)` with `(s - 1)`-server privacy | `three_server_dcnet_reconstructs_exact_message`, `two_corrupt_servers_learn_nothing_from_one_honest_pad`, `multi_slot_table_reconstruction`, `idle_client_all_zero_pads_cancel`, `dcnet_bandwidth_linear_in_slots` | [`PRGDiningCryptographers.lean`](VerifiedRiffle/PRGDiningCryptographers.lean) |
| Pre-established per-hop symmetric keys authenticating `E` upstream shuffle rounds without per-round public-key ElGamal re-encryptions | `bijective_pseudonym_map_preserves_batch_size`, `three_hop_symmetric_onion_peel`, `distinct_clients_map_to_distinct_pseudonyms`, `mandatory_dummy_keeps_round_count_constant`, `tampered_upstream_mac_triggers_accusation` | [`UpstreamAuthenticatedOnion.lean`](VerifiedRiffle/UpstreamAuthenticatedOnion.lean) |
| PRG-stream key-reuse across two epochs (`nonce_e1 = nonce_e2` cancels `(m1 + pad) - (m2 + pad) = m1 - m2`!) and malicious-client DC-net slot jamming accusation | `reusing_same_prg_pad_across_epochs_leaks_message_difference`, `silent_dropout_under_static_permutation_links_user_to_slot`, `fresh_per_epoch_pad_hides_second_message`, `malicious_dcnet_jammer_alters_slot_sum` | [`RiffleSoundnessExtractor.lean`](VerifiedRiffle/RiffleSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Plaintext-Difference Leakage Across Amortized Epochs If PRG Counter Is Not Advanced Per Round ([`RiffleSoundnessExtractor.lean`](VerifiedRiffle/RiffleSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Riffle avoids per-round public-key shuffles by shuffling PRG seeds **once** and expanding pads `PRG(seed, epoch)` for `E` rounds; if an implementation omits `epoch` from the PRG input (`pad` static), subtracting two rounds' shares cancels `pad` completely!
   - **Our Solution**: We formalize this exact two-time-pad cancellation witness and prove zero cross-round cancellation under distinct epoch-derived masks `pad_1, pad_2`.
2. **Why Static Permutation `π` Leaks Traffic Correlation If Clients Go Offline Mid-Epoch ([`UpstreamAuthenticatedOnion.lean`](VerifiedRiffle/UpstreamAuthenticatedOnion.lean))**:
   - **Open Problem During Verification**: Because `π` stays fixed for `E` rounds, if client `i` stops sending in round `e`, output slot `π(i)` simultaneously goes silent, linking `i ↔ π(i)`!
   - **Our Solution**: We formalize why every active registered client must transmit a fixed-size ciphertext (real or dummy) in all `E` rounds of the epoch!

## Scope

This repository mechanizes `E`-epoch verifiable-shuffle setup amortization, `(s-1)`-private DC-net downloads, fixed-permutation mandatory cover rounds, and PRG-reuse / silent-dropout defenses of Riffle.

## Axiom Audit

[`VerifiedRiffle/Audit/Axioms.lean`](VerifiedRiffle/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRiffle/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_riffle,
  author       = {Xu, Hao},
  title        = {{Verified Riffle}: A {Lean~4} Formalization of Hybrid Verifiable-Shuffle Upstream, PRG-Seeded Dining-Cryptographers Downstream, $E$-Round Setup Amortization, and Bandwidth Scaling},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-riffle}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Riffle: An Efficient Communication System With Strong Anonymity* by Albert Kwon, David Lazar, Srinivas Devadas, and Bryan Ford (Proceedings on Privacy Enhancing Technologies — PoPETs 2016, Issue 2, pp. 115–134). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
