#!/usr/bin/env bash
set -euo pipefail
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
lake env leanexport StarHeight -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
