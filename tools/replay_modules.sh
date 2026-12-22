#!/bin/sh
# Run after lake build. Replay each submodule in a separate process.
set -eu
cd "$(dirname "$0")/.."
lake env sh -c '
set -eu
for file in Dissections/*.lean
do
  m=${file#Dissections/}
  leanchecker --verbose "Dissections.${m%.lean}"
done
'
