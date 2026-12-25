# Statement review

The statement-review reference is the 22 December 2026 export at commit `6fcdaa67af4f44ffee0523e966f80f979345ea0c`. The original manuscript source SHA-256 values were:

- `paper/paper.lyx`: `9d482c21072595ca109e06cbe7463689886ff498db8d45a09f6aba461a0ff04e`
- `paper/paper.tex`: `2d4748f2350d874f1dd494563b33949d06114bcf629f84aff6d9de7976ed8fa4`

README.md records the two current source hashes.

## Provenance review of the December 23 UTC revision

Compared the reviewed source above with commit `19111d4981fedb18078fa50964e46d004673cf8f`, following the acknowledgements and bibliography merge (`efe2850287421bad9a2cc2ab716a70f95e71d4c4`). Both original source hashes were reproduced.

- The TeX changes are the added ARO and NSF acknowledgements, the corrected Connes–Narnhofer–Thirring title and the punctuation correction in the Kosaki title. Citation keys are unchanged.
- The LyX changes are the corresponding editorial edits plus text wrapping, blank lines and insignificant spaces after TeX control words in mathematical passages. No mathematical statement, hypothesis, formula, proof or numbering changed.
- Both PDFs have 39 pages, but pagination within the paper changed. The dashboard and `targets.json` retain the page references of the [reviewed December 22 PDF](https://github.com/shlyakhtenko/connes-stormer-shifts-f-invariant/blob/6fcdaa67af4f44ffee0523e966f80f979345ea0c/paper/paper.pdf).
- The `Entropy/` tree, `Entropy.lean`, Lean/Mathlib pins, `targets.json` and `proofs.json` are identical at the two commits. Consequently the existing 2,970-declaration audit and all 39 target statuses are retained, including the explicit Gaboriau–Lyons input for the general nonamenable case. This is a source-diff review, not a new Lean audit.

The TeX source contains 36 numbered theorem, lemma, proposition, corollary and definition environments. Appendix B adds one unnumbered pair of examples. The free-group specializations 1.2a and 1.3a bring the dashboard total to 39. STATUS.md maps each target to its main Lean declaration. The dashboard lists the supporting declarations as well. Some targets have several parts proved separately, particularly Lemma 5.1.

## Scope of the statements

| Manuscript | Comparison with the Lean formulation |
| --- | --- |
| 1.1 | The two equalities are packaged in `RecoversDensity`. Either conjugacy gives equality of base entropies. Matrix densities are positive definite. |
| 1.2–1.3 | The conclusion for a given conjugacy includes ratio equality and the extension with a character twist. The binary result is an equivalence. The external input is described below. |
| 1.2a–1.3a | These specialize the statements to finite free rank at least two. The regression suite follows the free-group imports and excludes the external module. |
| 2.1–2.4 | The tree proof includes arbitrary free bases, both iterated infima, the two ranks in the sublinear formula and vanishing. Normalization at the empty set in 2.4 follows the standing convention in Section 2. |
| 3.1–3.6 | The net formulation uses finite test channels and the predual topology. Conditional limits use both orders of conditioning. The difference requires an admissible generator. Center normalization, partition recovery and finite-dimensional Bernoulli bases are separate statements. |
| 4.1–4.2 | Equal product eigenvalues determine the central correction. The normalized invariant has separate scalar, rank-one and higher-rank nonscalar cases. |
| 5.1–5.3 | The chain rule, monotonicity and directed convergence are checked separately. The two dual equality cases have opposite conditioning algebras. Site information includes the increasing limit and the entropy bound. |
| 5.4–5.6 | Complementary conditioning gives the bound at every radius and for the sum of rates. The abelian supremum uses invariant MASAs, with attainment by a diagonal partition. |
| 6.1–6.6 | Both local corrections and both vanishing statements enter the coupling argument. The standard-module and corner statements retain their cyclicity and projection hypotheses. The final lifting result uses matched corners at every eigenvalue. |
| 7.1–7.6 | The averaged bound uses invariance after averaging. Enlargement cyclicity is almost sure for each fixed enlargement. Compatibility and rerooting, finite intersection of defects, uniform tail variation and the Reiter sequence are separate steps. |
| A.1–A.3 | The line formula includes the information rate. The label limit is log t, with rate (1 − r) log t. The coupling class imposes the module condition. Both maxima have a dimension-one witness. |
| B | The scalar action admits both a zero value and an undefined difference. For the product, `domainProduct` specifies the GNS representation, integrated trace, implemented shift and generating tensor channel. `domainFailure` gives both rates equal to negative infinity for every generator and every compatible chart, and proves that charts exist. |

## External theorem

The general countable nonamenable case uses `GaboriauLyonsInput G`. It specifies a probability law on rooted injections of the rank-two free group into G invariant under rerooting. The existence of this law for arbitrary countable nonamenable G is the Gaboriau–Lyons input. It is an explicit argument of the Lean theorems. The axiom audit checks the deductions from their stated hypotheses.

## Proof changes in the December 22 revision

**Notation.** The manuscript uses U and V for finite sets and E for a possibly infinite conditioning set in Section 5. Lean uses locally bound variables, including A and B for finite sets. Their types and the hypotheses on the sets are unchanged.

**Proposition 2.2.** The partition example preceding the proposition motivates the two orders in (2.2). The final two equalities of `exchange_exhaustions` prove both decompositions for invariant submodular functions without assuming a classical entropy formula.

**Lemma 3.2.** The simultaneous assertion is in `state_channel_limits`. For a single generating channel, `state_fixed_observation` proves both orders of the limit for an arbitrary fixed channel on a finite-dimensional algebra. The matrix coordinates used for that observation exist by `observation_coordinates`. No equivariance or approximation property is imposed on the fixed channel.

**Lemma 7.3.** The range of the supremum is the closure of the union of the increasing ranges, as proved in `site_projection_supremum` for any infinite subset of a chart. The measurable construction takes the embedded copy minus the first j elements of the ambient enumeration. The projections converge strongly on every vector by finite-support approximation. The transported tails also eventually avoid every point, so the rerooting argument needs no equivariance of the enumeration.

**Appendix B.** For each fixed classical block, `domain_label_gap` bounds the drop in conditional entropy between zero and the unrecovered label entropy. The squeeze in `domain_fixed_label_limit` gives the same limit before taking the infimum in the label variable.

## Appendix B proof route

The product is generated by the finite joint blocks in the representation of the integrated trace on continuous operator-valued functions on the binary process. The binary coordinate is pulled back along the quotient onto the integers. The block compressions handle words of probability zero separately. Generation follows because the resulting tests separate the represented algebra.

To identify the conditional rate of the centralizer observation, the proof uses the generating product channel as a second exhaustion. Independence cancels the classical entropy at each finite stage. Uniqueness of the conditional limit then identifies the two infima. The two exchange identities give the two negative-infinite rates before any subtraction is attempted.
