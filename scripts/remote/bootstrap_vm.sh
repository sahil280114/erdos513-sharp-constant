#!/usr/bin/env bash
# Erdos 513 build VM bootstrap. Run ON the VM (Ubuntu 24.04, x86_64) after the
# repository sources have been copied to ~/erdos513. Idempotent: safe to rerun.
#
# Downloads, all from official sources:
#   - Ubuntu packages: git curl rsync zstd tmux htop
#   - elan installer script (github.com/leanprover/elan), a few KB
#   - Lean 4.34.0 toolchain via elan, about 400 MB
#   - Mathlib and 8 dependency repositories at the commits pinned in
#     lean/lake-manifest.json (git clone), about 1 GB
#   - Mathlib's prebuilt cache via `lake exe cache get`, about 5 GB
set -euo pipefail
exec > >(tee -a "$HOME/bootstrap_vm.log") 2>&1

REPO="${REPO:-$HOME/erdos513}"
echo "[bootstrap] $(date -u +%FT%TZ) host=$(hostname) cores=$(nproc) mem_gb=$(free -g | awk '/Mem:/{print $2}') repo=$REPO"

echo "[bootstrap] installing system packages"
sudo apt-get update -y
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y git curl rsync zstd tmux htop

if [ ! -x "$HOME/.elan/bin/elan" ]; then
  echo "[bootstrap] installing elan (no default toolchain; the repo pins its own)"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
grep -q '.elan/bin' "$HOME/.profile" 2>/dev/null || echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$HOME/.profile"
elan --version

if [ ! -f "$REPO/lean/lean-toolchain" ]; then
  echo "[bootstrap] ERROR: $REPO/lean/lean-toolchain not found; copy the repository first" >&2
  exit 1
fi

cd "$REPO/lean"
echo "[bootstrap] pinned toolchain: $(cat lean-toolchain)"
lake --version            # elan fetches the pinned toolchain on first use
lean --version

echo "[bootstrap] fetching pinned dependencies and the Mathlib cache"
python3 -u run_lake.py exe cache get

echo "[bootstrap] dependency revisions (must match lake-manifest.json)"
for d in .lake/packages/*/; do
  printf '%s %s\n' "$(basename "$d")" "$(git -C "$d" rev-parse HEAD)"
done

echo "[bootstrap] disk after setup:"; df -h "$HOME" | tail -1
echo "[bootstrap] DONE $(date -u +%FT%TZ)"
