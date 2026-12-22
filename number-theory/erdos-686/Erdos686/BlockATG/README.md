# Lean supplement to *Prime divisors of quotients of consecutive products and a problem of Erdős*

22 December 2026 · Erdős problem 686 · Lean 4.34.1

## What is proved

Start with [the five self-contained targets](tools/Targets.lean), [the original negative answer](src/BlockATG/Erdos686.lean), and [the seven conclusions together](src/BlockATG/All.lean). The statements allow a lower interval starting at 1 and adjacent intervals. Division is in the rationals. The first two questions have the same quantified bodies as the [pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/686.lean), with a negation added outside each.

| Paper | Declaration in the namespace `BlockATG` | Source |
|---|---|---|
| Problem 686 | `not_erdos_686` | [Erdos686](src/BlockATG/Erdos686.lean) |
| Square variant | `not_erdos_686_square` | [Erdos686](src/BlockATG/Erdos686.lean) |
| Theorem 1 | `forbidden_progression` | [Erdos686](src/BlockATG/Erdos686.lean) |
| Corollary 3 | `many_prime_factors` | [Many](src/BlockATG/Many.lean) |
| Theorem 4 | `common_divisor` and `common_divisor_log` | [Application](src/BlockATG/Application.lean) |
| Proposition 13 | `distance_for_equal_lengths` | [Erdos686](src/BlockATG/Erdos686.lean) |
| Large-length exclusion for prime powers | `large_lengths` | [Erdos686](src/BlockATG/Erdos686.lean) |
| Theorem 9 (exclusion form) | `no_pair` | [Outer](src/BlockATG/Outer.lean) |

The fifth conjunct in `verified_results` is the integer form of Theorem 4. Theorem 9 is used in its proof. The joint proof includes no extra conjectural assumptions. Its cutoff witnesses have no numerical values in this work. No statement decides representability of 4 or 25. The leading constants and endpoint characterization in Theorem 2, the polynomial-height result in Lemma 7a and the count in Section 3.1 are proved in prose only. The formal argument for Corollary 3 uses the valuation comparison of Appendix A. Its final case analysis is more general than the equal-column shortcut in the text.

## Reading Proposition 12a

The proposition assembles results at several levels of the proof of Theorem 9. There is no separate Lean target for the proposition.

| Step in Section 5 | Where to check the construction |
|---|---|
| Common supports, Witt centers and jet orders | [WittMatrix](src/BlockATG/WittMatrix.lean) and [ProbeScaled](src/BlockATG/ProbeScaled.lean), especially `BlockATG.Probes.Shape.prime_certificate` |
| Order of choices and uniform signs | [Outer](src/BlockATG/Outer.lean), [PrimeSetup](src/BlockATG/Roots/PrimeSetup.lean), [Schedule](src/BlockATG/Roots/Schedule.lean) and [GraphCalibrate](src/BlockATG/GraphCalibrate.lean) |
| Local corrections and cleared matrices | [Precision](src/BlockATG/Roots/Precision.lean), [Clear](src/BlockATG/Transport/Clear.lean) and [GraphTrips](src/BlockATG/GraphTrips.lean) |
| Simultaneous matrices, heights, left inverses and matching | [CutPort](src/BlockATG/CutPort.lean), [Landing](src/BlockATG/Transport/Landing.lean) and [Supply](src/BlockATG/Transport/Supply.lean) |
| Nonvanishing and marked words | [Perfect](src/BlockATG/Price/Perfect.lean), [Budget](src/BlockATG/Price/Budget.lean), [Recovery](src/BlockATG/Price/Recovery.lean) and [WholeWord](src/BlockATG/Price/WholeWord.lean) |
| One reduction for both word lengths and recovery | [Fix](src/BlockATG/Price/Fix.lean), [Packet](src/BlockATG/Price/Packet.lean) and [Close](src/BlockATG/Price/Close.lean) |

The checks below compare the original mathematical sources with the archived results. No new kernel or Lean4Lean replay was run for this manuscript revision.

## Reproduction in a new directory

Use a short extraction path on Windows. Run the commands below from the extracted `BlockATG` directory. Replace each capitalized placeholder by a local path and quote it if it contains spaces. The Python scripts use only the standard library. They make no network requests. The package contains no generated Lean objects, compiler binaries or mathlib cache.

### Source identity and local records

A Python 3.10 or newer interpreter is sufficient for these two commands. They check bytes, the local import graph and correspondence of the saved transcripts to the sources. A new proof check requires the compilation and replay steps below.

```text
python -B -X utf8 tools/inventory.py .
python -B -X utf8 tools/verify_records.py
```

The SHA-256 digest of `sources.json` is `19e7215551b6165dcde279325c9b62204bc2f5ed8ec8d678d65580a02b27f90f`. The 754 modules consist of 332 in `BlockATG`, 369 in `OAI`, 40 in `BlockPrime` and 13 in `PrimeNumberTheoremAnd`. [SHA256SUMS](SHA256SUMS) covers every distributed file except itself.

### External prerequisites

* `LEAN` is the root of the [Lean 4.34.1 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.34.1) containing `bin/lean` and `bin/leanc`. The local compiler was a 64-bit Windows release at `5045d0056413266e57c625dcd7c365b10e377c52`. Make Git available on the command line.
* `MATH` is a compiled [mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Use the versions in [the pinned dependency manifest](upstream/uniform/lake-manifest.json). The eight additional packages belong in `MATH/.lake/packages/NAME`. Each checkout must retain its Git metadata and compiled `.lake/build/lib/lean` tree. The identity check verifies all nine Git HEADs against the manifest. Use a clean checkout. With the pinned toolchain active, a typical cache preparation in a separate directory is given below.
* `LEAN4LEAN_ZIP` is the [pinned Lean4Lean archive](https://codeload.github.com/digama0/lean4lean/zip/0985461090fdbfc0d69aaf3454bbf9fc25679431). The checker build verifies the 27 selected Lean4Lean and Batteries files by Git blob ID. Kernel-only verification can omit this archive and the checker build.
* `686.lean` is the optional [unmodified Formal Conjectures file](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/686.lean). Only the two statement bodies are read. The proof does not import Formal Conjectures.

```text
git clone https://github.com/leanprover-community/mathlib4.git MATH
git -C MATH checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
cd MATH
lake exe cache get
```

Return to the extracted `BlockATG` directory. The packaged builder invokes Lean directly using a project-local object directory and the pinned external paths. Lower `--jobs` if memory is limited. A fresh extraction contains no `obj` directory. If the toolchain or external dependencies change, start from a fresh extraction.

### Compile and check the target statements

```text
python -B -X utf8 tools/build.py . LEAN MATH --module BlockATG.Erdos686 --jobs 3
python -B -X utf8 tools/build.py . LEAN MATH --module BlockATG.All --jobs 3
python -B -X utf8 tools/compare.py . LEAN MATH --fc 686.lean
```

Without `--fc 686.lean`, comparison still checks all five targets but skips the text match to the original two questions. [Compare.lean](tools/Compare.lean) checks the statement expressions and the associated declaration kinds, types, universe parameters and available bodies. The targets are elaborated using only the external mathlib search paths. The implementation requires no import from another local research project.

### Check the proof terms

```text
python -B -X utf8 tools/checker.py . LEAN MATH LEAN4LEAN_ZIP
python -B -X utf8 tools/replay.py . LEAN MATH --module BlockATG.Erdos686 --theorem BlockATG.not_erdos_686 --method both
python -B -X utf8 tools/replay.py . LEAN MATH --module BlockATG.All --theorem BlockATG.verified_results --method both
```

For a kernel-only replay omit the first line and replace `--method both` by `--method kernel` in the other two lines. Local outputs are written under `obj`, `logs`, `comparison` and `independent`. The supplied records stay in `evidence`.

| Target | Local modules | Reachable constants | Lean kernel | Lean4Lean |
|---|---:|---:|---|---|
| `BlockATG.not_erdos_686` | 751 | 112,144 | [passed](evidence/BlockATG.not_erdos_686.kernel.json) | [passed, 109,879 declarations](evidence/BlockATG.not_erdos_686.lean4lean.json) |
| `BlockATG.verified_results` | 754 | 112,180 | [passed](evidence/BlockATG.verified_results.kernel.json) | [passed, 109,915 declarations](evidence/BlockATG.verified_results.lean4lean.json) |

Both replays start with an empty checking environment. They share the compiled-object loader and the traversal selecting the reachable declarations. Both report only `propext`, `Classical.choice` and `Quot.sound`. See [the kernel wrapper](upstream/uniform/Verify.lean), [the Lean4Lean wrapper](upstream/uniform/verification/VerifyIndependent.lean), [the checker build](evidence/checker.json), [statement comparison](evidence/Compare.json), [the import inventory](evidence/inventory.json) and [the summary](evidence/summary.json). These are local checks. External peer review is pending.

In the recorded final run both entry modules were re-elaborated with `--verify`, reusing respectively 750 and 753 previously built dependencies after checking the recursive source tags. The external mathlib artifacts came from a prebuilt cache. The two proof closures were fully replayed by both implementations. The `built` count is the number of newly compiled modules, while `checked` includes reused modules. The stored times measure the individual operations in those records.

### Optional regeneration

Use the pinned [Singmaster source archive](https://codeload.github.com/famininoo/singmaster-lean/zip/d645e6b0d695ce6121d4e5594a84c00d60c6ecdd) as `SING_ZIP` and a separate empty directory as `NEWROOT`. The script checks the pinned upstream manifest, adapts the exterior and interior proofs, then includes the problem-specific modules from the distributed `src/BlockATG` tree. It also uses two templates under `tools/inputs`. Regeneration should reproduce the exact `sources.json` and mathematical source files.

```text
python -B -X utf8 tools/port.py SING_ZIP NEWROOT
python -B -X utf8 tools/inventory.py NEWROOT
```

## Attribution

* [The Singmaster Lean project](https://github.com/famininoo/singmaster-lean/tree/d645e6b0d695ce6121d4e5594a84c00d60c6ecdd) provides the exterior construction, the port of the interior proof and the verification wrappers. Its final multiplicity theorem is not imported. See [the transformation](tools/transform.py), [prime-power matching](tools/mass.py), [interior adaptation](tools/inner.py) and [window choice](tools/choose_window.py).
* The 369 [OpenAI mathematical library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) modules are unchanged. The comparison uses its tensor geometry, including the polarization and height-price theorems.
* The interior argument is due to [Matomäki, Radziwiłł, Shao, Tao and Teräväinen](https://doi.org/10.1093/qmath/haac006). Its Lean sources incorporate [Mohammad Razeghi's SingmasterBounds](https://github.com/razeghi71/SingmasterBounds/tree/6bbbb9385706b1188192799e5a863deb31f4d0e1) and [Kontorovich, Tao and contributors' Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9). The two original problem statements are by The Formal Conjectures Authors.
* The files under [upstream](upstream) preserve the original notices, licensing and provenance records. Some names there refer to the full upstream distribution. Original licenses apply to their respective materials. The accompanying manuscript and the new research files are supplied for review. OpenAI Codex assisted with the research, adaptation, formalization, verification software and writing.
