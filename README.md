# Output-Feedback RISE Control With Exponential Tracking

Simulation code and Lean 4 verification files for the article "Output-Feedback RISE Control With Exponential
Tracking" by Omkar Sudhir Patil.

## Simulations

`simulation/run.sh` compiles the two simulators, regenerates every file in `simulation/data/`, and calls
`simulation/plot.py`. Requirements: g++, Python 3, NumPy, and Matplotlib.

    bash simulation/run.sh

- `simulation/twolink.cpp`: two-link manipulator with the developed controller, the developed controller with
  beta_1 = 0, and the state-feedback RISE controller.
- `simulation/uuv.cpp`: six-degree-of-freedom unmanned underwater vehicle with the same three controllers.
- `simulation/plot.py`: writes `figures/two-link.pdf`, `figures/uuv.pdf`, the performance tables
  `simulation/results-table.tex` and `simulation/results-table-uuv.tex`, and every number reported in the
  simulation section to `simulation/metrics.json`.

The closed loops are integrated with a fixed-step fourth-order Runge-Kutta method. The reported results use a step
size of 0.1 microseconds, and a full run of `run.sh` takes on the order of ten minutes. The stored data in
`simulation/data/` are the output of that run. To regenerate the figures, tables, and metrics from the stored data only:

    python3 simulation/plot.py

## Verification

`verification/RiseOFB.lean` contains machine-checked proofs, in core Lean 4 without Mathlib, of the algebraic
steps of the analysis: the error system development, the properties of the function Phi and of the auxiliary
signal, the bounds in the lemmas, the Lyapunov estimate under the gain conditions, the bound on the initial value
of the Lyapunov function, and the feasibility of the gain conditions. The comments in the file cite the equation
numbers of the article. The analytic steps of the proofs (absolute continuity, differentiation along Filippov
solutions, and the comparison argument) are not formalized.

    bash verification/check.sh

The script requires Lean 4 (version in `verification/lean-toolchain`) and prints PASS when every theorem checks
with no sorry and no nonstandard axiom.

## License

MIT License. See `LICENSE`.
