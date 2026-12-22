# Entropy for Free Group Actions and Rigidity of Connes–Størmer Shifts

Dima Shlyakhtenko

[Read the paper](paper/paper.pdf) · [Download the dashboard](https://github.com/shlyakhtenko/connes-stormer-shifts-f-invariant/raw/refs/heads/main/index.html) · [Browse the theorem checklist](STATUS.md)

## Where to start

The [paper](paper/) folder contains the 39-page PDF, the editable [LyX manuscript](paper/paper.lyx), and the [LaTeX export](paper/paper.tex) used to build the PDF.

To explore the proofs, download [index.html](index.html) and open the saved file in a browser. It works offline. Search for a paper number such as **7.3** or for a Lean name. Expand a result to see the statement, dependencies, source location, proof, and axioms. GitHub's file viewer may display HTML source instead of the interactive page.

The December 22 check covers 37 manuscript targets and two free-group specializations. All 2,970 theorem and lemma declarations passed the axiom audit. The general nonamenable cases of Theorem 1.2 and Corollary 1.3 take the Gaboriau–Lyons random embedding theorem as an explicit hypothesis. The free-group specializations are independent of this input.

## Repository guide

| Path | Contents |
| --- | --- |
| [Entropy.lean](Entropy.lean) | Entry point importing the formalization |
| [Entropy/Tree](Entropy/Tree/) | Free groups, submodularity, exhaustion identities, and random embeddings |
| [Entropy/Channel](Entropy/Channel/) | Channels, generating families, and conjugacy |
| [Entropy/Matrix](Entropy/Matrix/) | Entropy, operator algebras, couplings, rigidity, and the applications |
| [Entropy/External](Entropy/External/) | Statement of the Gaboriau–Lyons input |
| [STATUS.md](STATUS.md) and [REVIEW.md](REVIEW.md) | Theorem numbers, Lean declarations, and scope of the correspondence |
| [targets.json](targets.json) and [proofs.json](proofs.json) | Manuscript mapping and generated axiom audit |
| [scripts](scripts/) and [site](site/) | Verification, regression tests, and the dashboard generator |
| [PLAN.md](PLAN.md), [TOMITA.md](TOMITA.md), and [DEAD_ENDS.md](DEAD_ENDS.md) | Original strategy, the modular theory argument, and implementation notes |

## Reproduce the current check

The core pins Lean 4.30.0 and Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f. From a fresh checkout with Elan, Python 3.10 or newer and Make, fetch the pinned dependencies and the Mathlib cache.

```sh
lake exe cache get
make check
```

Use `make verify` for a quick offline freshness and consistency test, without rerunning Lean. Node, when present, checks JavaScript syntax.

## Maintain the record

1. Add a Lean module under `Entropy/` and import it from `Entropy.lean`. Use namespace `Entropy` and one named theorem or lemma per declaration, starting on a new line. Keep the audit parser in sync if the naming convention changes.
2. Add the fully qualified proof names to the appropriate rows of `targets.json`. Keep the pending hypotheses in `remaining`. Dependencies are the chosen proof route and can differ from the order of the manuscript.
3. Compare the full formal statement to the paper. Only after this review set `complete` to the final declaration, clear `remaining` and ensure the cited prerequisites are checked. The review of mathematical correspondence is human work. A passing build by itself does not promote a manuscript target.
4. Run `make check`. It builds the core, runs `#print axioms` for each named theorem, accepts only propext, Classical.choice and Quot.sound, fingerprints the sources and pins, generates both reports and tests them. A changed Lean file invalidates the prior audit. Commit the changes together. The generated HTML is self-contained.

**Status vocabulary.** Checked means the complete target has an audited final declaration. Partial means a supporting result passed the audit. Unbuilt means the proposed supporting code has no successful audit yet. Planned means there is an obligation and no associated implementation. A target count measures coverage of the manuscript, including definitions, and does not estimate the fraction of mathematical work done.

## Source baseline

The reference is the 39-page revision of 22 December 2026, LyX version 36. The paper directory contains the manuscript and its PDF.

| File | SHA-256 |
| --- | --- |
| paper/paper.lyx | `9d482c21072595ca109e06cbe7463689886ff498db8d45a09f6aba461a0ff04e` |
| paper/paper.tex | `2d4748f2350d874f1dd494563b33949d06114bcf629f84aff6d9de7976ed8fa4` |

## Building the paper

From the repository root, run the following with a full TeX Live installation.

```sh
cd paper
latexmk -pdf paper.tex
```
