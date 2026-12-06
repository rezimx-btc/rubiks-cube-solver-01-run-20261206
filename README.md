[![Rubik's Cube Solver](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/rezimx-btc/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/rezimx-btc/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

# Rubik's Cube Solver

A from-scratch Kociemba two-phase solver in TypeScript (Node 22, stdlib only),
built for make.fun's "Build the best Rubik's Cube solver, 6 December 2026"
bounty ($150 in USDC).

## Method

One program answers all 10 instances of a set. It reads
`<MAKEFUN_INPUT_DIR>/<id>/cube.txt` (a 54-character Kociemba facelet string)
and writes `<MAKEFUN_OUTPUT_DIR>/<id>/solution.txt` (space-separated moves,
half-turn metric).

- **Phase 1** reaches the subgroup H (all corners and edges oriented, slice
  edges in the slice) using the twist / flip / slice coordinates with BFS
  pruning tables, including a joint (twist, flip) table.
- **Phase 2** solves inside H using the corner/edge permutation coordinates
  (urfToDlf, urToDf) plus slice permutation and parity, again with BFS
  pruning tables.
- The search is a deterministic IDA* over fixed node budgets (10M nodes per
  attempt, 400M for the whole run, phase-1 slack 3, per-H-state phase-2 cap
  200k nodes) — the wall clock is never read, so two runs write identical
  bytes.
- Each cube is tried from 24 viewpoints (6 whole-cube orientations x
  cube/inverse x normal/mirror); every candidate solution is verified
  against the original cube before it can win, and adjacent same-face moves
  are merged at the phase junction.

## Results (practice set, kit scorer)

- **Score 684,744 / 1,000,000** — all 10 instances answered, average
  19.1 moves (16–20 per cube).
- House baseline (make.fun's own two-phase 1.0.0) scores 564,967 on the same
  set.
- Runtime ~10 s locally for the whole set (wall budget 60 s), deterministic:
  two runs produce byte-identical outputs.

## Run

```sh
MAKEFUN_INPUT_DIR=<input dir> MAKEFUN_OUTPUT_DIR=<output dir> node main.ts
```

No dependencies, no install step, no network. `main.ts` at the repository
root is the entrypoint the grader runs with Node 22.

## License

MIT — see [LICENSE](LICENSE).
