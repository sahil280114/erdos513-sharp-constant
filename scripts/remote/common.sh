#!/usr/bin/env bash
# Shared settings for the remote build VM helpers.
# Connection details live in the untracked scripts/remote/vm.env of the MAIN
# checkout, so git worktrees of this repository reuse them automatically.
set -euo pipefail
_here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
_common="$(git -C "$_here" rev-parse --path-format=absolute --git-common-dir)"
MAIN_ROOT="$(dirname "$_common")"
LOCAL_ROOT="$(git -C "$_here" rev-parse --show-toplevel)"
ENV_FILE="${ERDOS_VM_ENV:-$MAIN_ROOT/scripts/remote/vm.env}"
[ -f "$ENV_FILE" ] || { echo "[remote] missing $ENV_FILE" >&2; exit 2; }
# shellcheck disable=SC1090
. "$ENV_FILE"
if [ -z "${ERDOS_VM_DIR:-}" ]; then
  if [ "$LOCAL_ROOT" = "$MAIN_ROOT" ]; then VM_DIR=erdos513; else VM_DIR="wt/$(basename "$LOCAL_ROOT")"; fi
else
  VM_DIR="$ERDOS_VM_DIR"
fi
SSH_OPTS=(-i "$VM_KEY" -o IdentitiesOnly=yes -o ServerAliveInterval=30
  -o ServerAliveCountMax=6 -o ControlMaster=auto
  -o "ControlPath=$HOME/.ssh/cm-erdos-%C" -o ControlPersist=15m -o ConnectTimeout=20)
