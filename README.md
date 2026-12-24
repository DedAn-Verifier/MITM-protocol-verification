# Promela/SPIN Models for MITM Protocol Verification

This repository contains the Promela model sources for temporal verification of authentication and key-establishment protocols.

## Contents

- `EAP_TLS/` — EAP-TLS 1.3 specification-aligned model and controlled acceptance-gate modification.
- `SSH/` — SSH RFC 4253 transport model, controlled exchange-hash modification, and transport plus RFC 4252 public-key user-authentication model.
- `Kerberos/` — Kerberos V5 Authentication Server / Ticket-Granting Server abstraction.
- `Needham_Schroeder/` — original Needham–Schroeder public-key model, Lowe-corrected model, and symmetric-key models with and without old-session-key compromise.
- `TLS_1_3/` — TLS 1.3 full-handshake abstraction with client authentication.
- `STS/` — basic Station-to-Station model and controlled uncoupled-authentication modification.

## Requirements

- SPIN (SPIN 6.5.2)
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

## Batch verification scripts

Two Bash scripts are provided for repeatable LTL checks. Keep `verify_model.sh` and `verify_all_models.sh` in the same directory. They require Bash, SPIN, GCC, and standard Unix tools. Run them in Linux or Ubuntu WSL.

### `verify_model.sh`: one model

```bash
./verify_model.sh --help
./verify_model.sh STS/sts_basic_spec_aligned.pml
./verify_model.sh STS/sts_basic_spec_aligned.pml ../experiments/single-STS
```

Syntax: `./verify_model.sh MODEL.pml [RESULTS_ROOT]`

- `MODEL.pml` is the path to one Promela source file.
- `RESULTS_ROOT` is the **exact** output directory. If omitted, a directory named `MODEL-YYYYMMDD_HHMMSS` is created next to the source model.
- The script detects named inline declarations of the form `ltl property_name { ... }` and runs `spin -search -ltl property_name` separately for each.
- A copy of the model is stored once at `RESULTS_ROOT/MODEL_NAME/MODEL.pml`.

### `verify_all_models.sh`: all or selected models

```bash
./verify_all_models.sh --help
./verify_all_models.sh
./verify_all_models.sh STS-test STS ../experiments \
  sts_basic_spec_aligned.pml sts_uncoupled_authentication_mutation.pml
```

Syntax: `./verify_all_models.sh [PREFIX] [MODEL_DIRECTORY] [OUTPUT_BASE_DIRECTORY] [MODEL1.pml ...]`

- `PREFIX`: beginning of the timestamped result-directory name; default `Models`.
- `MODEL_DIRECTORY`: directory to scan; default `.` (current directory).
- `OUTPUT_BASE_DIRECTORY`: directory **in which** the result directory is created; default is the parent of `MODEL_DIRECTORY`.
- `MODEL1.pml ...`: optional list of filenames from `MODEL_DIRECTORY`. If omitted, all `*.pml` files **directly inside** `MODEL_DIRECTORY` are processed (not recursively).
- Output directory: `OUTPUT_BASE_DIRECTORY/PREFIX-YYYYMMDD_HHMMSS/`.
- The script calls `verify_model.sh` for each selected file, sharing one result directory and one CSV summary.

**Repository layout note:** The protocol models listed above are arranged in subdirectories (`STS/`, `SSH/`, etc.). Running `verify_all_models.sh` at the repository root does **not** search those subdirectories. Run it once per protocol directory, or pass a directory containing the models you want to verify.

### Results and counterexamples

```text
PREFIX-YYYYMMDD_HHMMSS/
  environment.txt
  results.csv
  model_name/
    model_name.pml
    property_name/
      verification.log
      model_name.pml.trail      # only if SPIN produced a trail
      counterexample.txt       # only if a trail was found
```

- `results.csv` uses semicolons (`;`) and includes model, property, errors, depth, stored states, result, exit code, and report paths.
- `environment.txt` records the date, SPIN and GCC versions, Git commit hash, and `git status --short` (when available).
- Each verification runs in its own property directory; the generated `pan` executable and `_spin_nvr.tmp` are removed afterward.
- To replay a counterexample from its property directory:

```bash
spin -t -p -g -l -k model_name.pml.trail ../model_name.pml
```

### Interpretation and limitations

- `PASS` means the run reported `errors: 0` without the script detecting its listed failure indicators; it is not an unconditional proof of security or verification completeness.
- `FAIL` means SPIN reported one or more errors. For properties deliberately written as **negated reachability** claims, this can mean the target event was successfully reached.
- `INCOMPLETE` means no parsable result was found or the script detected a failure condition. Inspect `verification.log` in all cases, especially for depth limits, warnings, or resource exhaustion.
- The scripts recognize only **named inline** `ltl NAME { ... }` declarations on one line at their start. External LTL files, unnamed formulas, and other claim formats are not discovered automatically.
- `verify_all_models.sh` does not recurse into subdirectories. It does not automatically prevent repeated model names or duplicate rows if rerun into an existing results directory.
