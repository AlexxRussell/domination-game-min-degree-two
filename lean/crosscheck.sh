#!/usr/bin/env bash
# Optional second kernel. Run after build.sh. Exports the main theorems with leanexport and
# checks the export with nanoda, permitting only the three standard axioms.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
TOOLCHAIN="leanprover--lean4---v4.37.1"
if [ -z "${LEAN_BIN:-}" ]; then
  for h in "${ELAN_HOME:-}" "$HOME/.local/share/left-to-solve/elan"; do
    if [ -n "$h" ] && [ -x "$h/toolchains/$TOOLCHAIN/bin/lean" ]; then LEAN_BIN="$h/toolchains/$TOOLCHAIN/bin"; break; fi
  done
fi
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH"
export LEAN_PATH="$PWD/.build"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
leanexport AuditDomGame -- \
  DomGame.not_half_conjecture_min_degree_two \
  DomGame.infinite_disconnected_7_13 \
  DomGame.infinite_disconnected_10_19 \
  DomGame.not_half_conjecture_min_degree_two_connected \
  DomGame.infinite_connected_13_25 \
  AuditDomGame.audit_K3_gameDom \
  AuditDomGame.audit_C5_gameDom \
  AuditDomGame.audit_not_half_conjecture_min_degree_two \
  AuditDomGame.audit_infinite_disconnected_7_13 \
  AuditDomGame.audit_infinite_disconnected_10_19 \
  AuditDomGame.audit_not_half_conjecture_min_degree_two_connected \
  AuditDomGame.audit_infinite_connected_13_25 > "$TMP/export"
cat > "$TMP/config.json" <<JSON
{ "export_file_path": "$TMP/export", "use_stdin": false, "num_threads": 4,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "pp_declars": ["DomGame.not_half_conjecture_min_degree_two", "DomGame.not_half_conjecture_min_degree_two_connected"],
  "pp_to_stdout": true, "print_success_message": true }
JSON
nanoda_bin "$TMP/config.json"
