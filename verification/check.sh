#!/bin/sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in 001-finite-group-sampling/Balanced.lean 002-tripartite-cube/ThreeParts.lean; do
    name=$(basename "$file" .lean)
    lake env lean "$file" >"$tmp/out" || { cat "$tmp/out"; exit 1; }
    grep 'depends on axioms' "$tmp/out" >"$tmp/axioms"
    diff -u "verification/$name.txt" "$tmp/axioms"
    echo "$name verified"
done
