# Promela/SPIN Models for MITM Protocol Verification

This repository contains the Promela model sources prepared for the MSc thesis on temporal verification of authentication and key-establishment protocols.

## Contents

- `EAP_TLS/` — EAP-TLS 1.3 specification-aligned model and controlled acceptance-gate modification.
- `SSH/` — SSH RFC 4253 transport model, controlled exchange-hash modification, and transport plus RFC 4252 public-key user-authentication model.
- `Kerberos/` — Kerberos V5 Authentication Server / Ticket-Granting Server abstraction.
- `Needham_Schroeder/` — original Needham–Schroeder public-key model, Lowe-corrected model, and symmetric-key models with and without old-session-key compromise.
- `TLS_1_3/` — TLS 1.3 full-handshake abstraction with client authentication.
- `STS/` — basic Station-to-Station model and controlled uncoupled-authentication modification.

## Requirements

- SPIN (the thesis experiments used SPIN 6.5.2)
- A C compiler such as `gcc` for verifier generation

## Running a model

From the repository root, for example:

```bash
spin -search EAP_TLS/eap_tls13_spec_aligned.pml
spin -search SSH/ssh_transport_rfc4253_spec_aligned.pml
spin -search Kerberos/kerberos_v5_as_tgs_spec.pml
spin -search Needham_Schroeder/nspk_original_lowe.pml
spin -search TLS_1_3/tls13_full_client_auth_spec_aligned.pml
spin -search STS/sts_basic_spec_aligned.pml
```

Some models define multiple LTL properties. Check the LTL declarations in the source and select a property explicitly when required by your SPIN setup, for example:

```bash
spin -search -ltl property_name path/to/model.pml
```

To inspect a saved counterexample trail after a verification run, use the model and trail produced by that run, for example:

```bash
spin -t -p -g path/to/model.pml
```

## Important interpretation notes

- These are finite Promela abstractions, not byte-level implementations of the RFCs.
- A PASS result applies to the selected properties and the configured finite model; it is not a proof that a complete deployed implementation is free of vulnerabilities.
- Files containing `mutation` or `modification` in their names are deliberate negative-control experiments. They do **not** claim that the corresponding standards are vulnerable.
- The Needham–Schroeder public-key model represents the historically known Lowe attack. The symmetric-key old-key-compromise model uses an explicitly changed attacker-knowledge assumption.
- Preserve the distinction between specification-aligned models, known attack cases, and controlled modifications when presenting results.

## Suggested citation

If you use these files in a report or presentation, cite the associated thesis and the relevant protocol standards or original attack papers. Update this README with the final thesis bibliographic details before publishing the repository.
