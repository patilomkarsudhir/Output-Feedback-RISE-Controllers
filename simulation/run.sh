#!/usr/bin/env bash
# Reproduces the closed-loop data of Section V. Requires g++ and Python 3 with NumPy and Matplotlib.
# ./twolink alpha_1 alpha_2 k beta_1 alpha_3 beta_2 mode step horizon output e_pos(0) xdot(0) [log_interval]
# ./uuv     alpha_1 alpha_2 k beta_1 alpha_3 beta_2 mode step horizon output [log_interval]
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -o twolink twolink.cpp
g++ -O2 -o uuv uuv.cpp
mkdir -p data
(
G="3 5 10 40 50 60"; IC="1.0 0.5"
./twolink $G 0 1e-7 20 data/ofb_h1e-7.csv $IC
./twolink 3 5 10 0 50 60 1 1e-7 20 data/nosign_h1e-7.csv $IC
./twolink $G 2 1e-7 20 data/sfb_h1e-7.csv $IC
./twolink $G 0 1e-6 20 data/ofb_h1e-6.csv $IC
./twolink $G 0 1e-5 20 data/ofb_h1e-5.csv $IC
./uuv 1 2 3 3 20 10 0 1e-6 40 data/uuv_ofb_h1e-6.csv
./uuv 1 2 3 3 20 10 0 1e-5 40 data/uuv_ofb_h1e-5.csv
./uuv 1 2 3 3 20 10 2 1e-7 40 data/uuv_sfb_h1e-7.csv
) &
(
./uuv 1 2 3 3 20 10 0 1e-7 40 data/uuv_ofb_h1e-7.csv
./uuv 1 2 3 0 20 10 1 1e-7 40 data/uuv_nosign_h1e-7.csv
) &
wait
# Initial transients of the developed controller with fine logging (10 us and 0.1 ms), used for the peak control effort
./twolink 3 5 10 40 50 60 0 1e-7 0.05 data/ofb_peak.csv 1.0 0.5 1e-5
./uuv 1 2 3 3 20 10 0 1e-7 0.3 data/uuv_ofb_peak.csv 1e-4
[ "${NOPLOT:-0}" = 1 ] || python3 plot.py
