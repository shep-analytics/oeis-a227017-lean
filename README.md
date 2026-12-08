# A Lean 4 proof of the index-shifted closed form for OEIS A227017

This repository contains a machine-checked proof, in Lean 4 with Mathlib, of
the closed form for [OEIS A227017](https://oeis.org/A227017), Clark
Kimberling's floor of the harmonic mean of the integers
`g(n-1)+1, ..., g(n)`, where `g(n) = n(3n-1)/2` is the pentagonal number
A000326. The entry has offset 1 and starts 1, 3, 8, 17, 28, 43, 60, ...

**This is an easy estimate, not a research result.** The harmonic mean of a
block of consecutive integers is squeezed between two explicit quantities
whose floors agree. The estimate is tight (the margin is about 5e-6 at
`n = 200`), so the proof uses exact rational bounds. The value of the
formalization is that the closed form in the entry is still marked
"(conjectured)", and the way it is printed does not match the entry's own
offset.

**The formulas in the entry, and the index shift.** The entry lists three
formulas, all marked "(conjectured)", all from Kimberling's original
submission of Jul 1 2013 and never edited since:

```text
a(n) = (1/4)*(1 - (-1)^n + 4*n + 6*n^2)
a(n) = 2*a(n-1) - 2*a(n-3) + a(n-4)  for n > 1
G.f.: (-1 - x - 2*x^2 - 3*x^3 + x^4)/((-1 + x)^3 (1 + x))
```

Write `f(n) = (1 - (-1)^n + 4n + 6n^2)/4`. With the entry's offset 1, `f(n)`
is the value one index later: `f(1) = 3 = a(2)`, `f(2) = 8 = a(3)`, and so
on. So, as printed, the closed form is false for every `n ≥ 1`. The printed
recurrence also fails, at `n = 5` (it gives 29, while `a(5) = 28`), because
it reaches back to `a(1)`; it holds for `n ≥ 6`. The generating function is
right only when read as `Σ_{n≥0} a(n+1) x^n`. All three are consistent with
the list having been written for a 0-indexed list while the entry has offset 1.

**What is proved.** The Lean statement is `OEIS227017.full_result` in
`Proof.lean`:

```text
for every n ≥ 2:   a(n) = f(n-1) = (6n^2 - 8n + 3 + (-1)^n)/4
a(1) = 1
for every n ≥ 1:   a(n) ≠ f(n)        (the closed form as printed is false)
```

The recurrence (for `n ≥ 6`) and the shifted generating function follow from
the first two lines by routine algebra. They are not separately formalized
here, but I checked them numerically with exact rational arithmetic for
`n ≤ 200`, and against the full b-file. Even the shifted closed form needs
the separate fact `a(1) = 1`, because `f(0) = 0`.

**What this does and does not claim.** I have not found a published proof of
the closed form. This formalization should be presented as a machine-checked
closing of a stale OEIS label, in the index-shifted reading, not as new
mathematics. The literal printed reading is false, as the Left to Solve
disproof (PR [#113692](https://github.com/lefttosolve2/open-math-agents/pull/113692),
shortened from @ali-hamdan-007) shows. I am not disputing that result.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB
of disk for Mathlib, and a network connection for the first Mathlib cache
download.

```bash
lake exe cache get && lake build
```

This version of Lake (`v4.36.0-rc1`) has no `-j` flag. To limit CPU on a
shared machine, run `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. The first
`import` may take a minute; after that the proof itself compiles quickly. A
warning about adding `module` to the start of the file is harmless and can
be ignored.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib
commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag),
recorded in `lakefile.toml` and `lake-manifest.json`.

The kernel should accept the proof with no `sorry`, no `admit`, no
`native_decide`, and no axioms beyond the standard ones:

```text
'OEIS227017.full_result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The build prints that axiom list (`#print axioms OEIS227017.full_result` at the end
of `Proof.lean`). You can also run:

```bash
lake env lean Proof.lean
```

## Layout

- `Statement.lean`: the original reference statement (the definitions of
  `g`, `a` and `f`, and the theorem `main`, with its proof left as `sorry`).
  It is not built by `lake`. `Proof.lean` contains the same definitions
  verbatim.
- `Proof.lean`: the proof of `OEIS227017.full_result`, whose statement is the
  theorem `main` in `Statement.lean`. This is the formalization written by
  Claude Code, chosen as the primary file.
- `alternatives/codex/FULL_PROOF.lean`: a second formalization, which also
  compiles and proves the same statement (as `full_result`).
- `lefttosolve/statements-oeis-a227017.lean`: a proposed replacement for
  Left to Solve's official statement. It uses the definitions of this
  project (an equivalent but differently written `a`), and the proof has not
  been ported to the official definition of `a`.

## Credit

The sequence and the printed formulas are by Clark Kimberling (2013). The
disproof of the printed reading on Left to Solve is by @ali-hamdan-007 and
@LordMike. This Lean formalization is by Alexander Sheppert with AI assistance
(Claude Code, Codex, Grok), machine-checked in Lean 4 + Mathlib. An Auditor
review on December 7, 2026 confirmed that the statement is faithful to the
entry, and asked that the result be described as an index shift, with the
recurrence and generating function caveats stated above.

## License

This project is licensed under the Apache License 2.0, the same license as
Mathlib. See `LICENSE`.
