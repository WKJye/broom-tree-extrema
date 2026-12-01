#!/bin/sh
set -eu
cd "$(dirname "$0")"
tectonic main.tex
cp main.pdf manuscript.pdf
