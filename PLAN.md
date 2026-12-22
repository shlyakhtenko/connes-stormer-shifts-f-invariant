# Formalizing entropy and rigidity

Dima Shlyakhtenko · *Entropy for Free Group Actions and Rigidity of Connes–Størmer Shifts*

Proof plan against the revised 38-page manuscript of 20 December 2026

## Targets and order

**Prove Theorem 1.1 first.** The full Bernoulli shift requires the left–right invariant. The centralizer shift requires the supremum over invariant MASAs. The two arguments share the exchange identity in Proposition 2.2. **Prove Theorem 1.2 on a separate branch of the argument.** In the nonamenable case the two base entropy contributions cancel. The conclusion concerns ratio groups and extension of a conjugacy.

| Destination | Inputs to assemble | Exact scope |
| --- | --- | --- |
| Theorem 1.1 | 3.6 and 5.6, transport by conjugacy | For every finite rank r ≥ 1, f_lr(αᴰ, ψᴅ) = f_ab(σᴰ) = Hᴅ |
| Theorem 6.5 | Concrete cyclicity, direct convergence of tail projections, then 6.4 in both directions | Equal ratio groups for free groups of rank ≥ 2 |
| Theorem 1.2 | 7.6 and nonamenability of 𝔽₂ → 6.4 twice → 6.6 | For countable nonamenable G, Λᴅ = Λᴇ and θ extends equivariantly up to a character homomorphism |
| Corollary 1.3 | 1.2 and the two-point spectrum calculation | Equality of ratio groups characterizes conjugacy for binary bases |
| Appendices | A.1–A.3 and B | Variational formulas, module dimension and admissibility examples |

The exact extension in 1.2 is a state-preserving normal isomorphism T restricting to θ and satisfying αᴱ_g ∘ T = βᴱ_{χ(g)} ∘ T ∘ αᴰ_g. The untwisted full conjugacy may have a different restriction. No target asserts entropy invariance for all nonamenable groups or the sufficiency of entropy and ratio data in higher dimensions.

## What already works

The core uses Mathlib's `FreeGroup ι`, indexed by a finite type of generators. Finite blocks are `Finset`s. Edges join x to sx. The set function takes values in ℝ and the infimum in `EReal`. The final declaration for **Corollary 2.4** is `Entropy.free_vanishing` in `Entropy/Tree/Balls.lean`. The definition of `f` takes an infimum over actual finite sets containing 1 with paths inside the set to every vertex. The theorem uses the union–intersection inequality, proved equivalent to the manuscript's one-point condition by `submodular_iff`.

The proof avoids the full asymptotic assertion of Lemma 2.3. Put κ = 2r − 1. Parity of reduced word length and the triangle inequality give Bₙ₊₁ ∩ sBₙ₊₁ = Bₙ ∪ sBₙ. Thus

    Fₙ₊₁(a) + Fₙ(a) ≤ a(Bₙ₊₁) − κ a(Bₙ).

For the cardinality function a cover of the sphere gives |Bₙ₊₁| ≤ 2Fₙ(size) + κ|Bₙ|. The two estimates imply Fₙ(size) ≤ 1 and |Bₙ| + 1 ≤ 2κⁿ for r ≥ 2. For the function in the corollary, rootedness of the balls and f ≥ 0 give Fₙ ≥ 0. Hence κⁿa({1}) ≤ a(Bₙ) = o(κⁿ). Translation invariance and submodularity finish the proof. This is directly usable in 6.2 and 7.2.

## Section 2 is checked

**Proposition 2.2.** ConditionalLimit.lean uses the finite-subset filter, translates both variables and passes submodularity to each limit. The same comparison applies to the transpose, including infinite negative marginal infima.

**Lemma 2.1 is checked.** The proof in Nielsen.lean minimizes total length on an elementary orbit, then minimizes the sum of the ranks of half-words for both orientations. The unique descending edge property forces a minimizing basis to contain every standard letter up to sign. The resulting elementary path transfers the infimum by Change.lean.

**Lemma 2.3.** Sphere.lean gives both bounds on the finite differences. Sublinear.lean compares the recurrence with ball cardinality. For a sublinear sequence this yields f(a) ≤ (1 − r)a(Bₙ) ≤ Fₙ(a). The squeeze proves the rank-one result directly. For larger rank, rescale the extended-real limit by the negative reciprocal of r − 1.


### 2. Verify the finite-dimensional entropy inputs

The matrix proof in Entropy/Matrix runs from Spectral.lean to SSA.lean. For t > 0, maximize the quadratic functional in Resolvent.lean by solving σY + tYρ = ρ in two eigenbases. A test matrix on the smaller system lifts by tensoring with the identity. The resulting bound on the resolvent gives monotonicity of the difference of the two finite logarithmic sums in LogPath.lean. The endpoint limits yield relative entropy monotonicity for supported pairs. Reference.lean proves support for the product of the two marginals and identifies the relative entropy with mutual information. SSA.lean regroups the factors to prove strong subadditivity, including singular states.

For data processing, transfer the quadratic bound by the Schwarz inequality for a unital completely positive map. Check opposite algebras and finite direct sums separately. Establish continuity of conditional entropy in finite dimension. Add a finite classical measurement and Fano's inequality for 5.6.

### 3. Construct the left–right invariant

Implement the algebra of local tensors and its completion, the product state, the GNS space, standard form, modular conjugation and the product expectations. Define generating channels using pointwise ultraweak approximation. For (3.1) prove positivity, the two marginals and symmetry of the commuting left–right pairing.

For Lemma 3.2 use compatibility and strong subadditivity, then data processing and the generating approximation to identify the infimum over all test channels. For Theorem 3.3 apply 2.2 and `difference_eq`. Keep each admissibility proof with its channel. Definition 3.4 also requires the central term and its sum to be defined. Test both indeterminate cases.

Prove 3.5 for a classical partition channel. In 3.6 compute first the pure joint density on a matrix summand. For a direct sum with weights p prove h(U) = |U|H(ρ) and c(U) = |U|(H(p) − H(ρ)). Identify the center, add its H(p) correction, and divide by two.

### 4. Split the local and infinite conditioning problems

**Section 4.** Group the finite tensor basis by equal product eigenvalues. Count at most (1+n)ᵈ distinct profiles and apply the matrix entropy bound to their distribution. Prove 0 ≤ bᴅ(n) ≤ d log(1+n) and the exact formulas of 4.1. Only the logarithmic estimate and local formulas enter rigidity. Prove divergence for nonscalar D by the lattice projection and Fourier argument separately for 4.2.

**Lemmas 5.1–5.3.** Develop Araki relative entropy, approximation along increasing von Neumann algebras, vector-state duality and the product equality criterion. Independently formulate the tree calculation for abstract site functions satisfying the mass identity, disjoint-set inequality, chain rule and exhaustion. Record a separate task for deriving each input from the operator algebra definitions.

**Theorem 5.4.** Construct the left-continuous distribution functions of the reveal times, prove their boundary values and the domination off newly added times. Build the increasing real-line action with disjoint half-open letter regions. Prove equivariance and both interval bounds. The checked `F_nonneg_of_cover` gives the last finite sum. Pass to finite limits using the opposite radius-zero lower bounds. Reuse this proof with averaged information functions in 7.1.

**Theorem 5.6.** Show an invariant MASA of the centralizer remains maximal abelian in the full product under the almost periodic hypothesis. For P = Q = JCJ apply 5.4. For the other conditioning limit use product expectations, copied labels, data processing and Fano. Apply 2.2 and realize equality on the product diagonal. Assemble 1.1.

### 5. Prove rigidity in two stages

**Section 6 and Theorem 1.2a.** The concrete coupling, cyclicity, standard representation, tail orbit, matched corners, ratio equality and lifting are checked. FreeGroupRigidity constructs both product shifts before quantifying over conjugacies. The extension agrees with θ on the centralizer. Composing it with the diagonal correction gives the full conjugacy. Keep this module independent of the external random embedding input.

**Section 7.** Import Entropy.External.GaboriauLyons and take GaboriauLyonsInput G as the external input for countable nonamenable G. The existence of this law is outside the present proof goal. Prove the rerooting identities and the subgroup specialization locally. Retain the separate proof of nonamenability of 𝔽₂. Prove the averaged inequality, measurability via countable tests, cyclicity on finite enlargements and compatibility of site projections. Use the defect-set spectral law and the first nonempty exterior strip. In 7.6 check the direction s⁻¹ on indices and g⁻¹ on vectors using all finite inclusion events. Average only after controlling the tail variation. The contradiction supplies the cofinite nonvanishing required by 6.4, then apply 6.6 and derive 1.3.

### 6. Appendices and audit

Develop A.1 using quantum auxiliary blocks, A.2 using the module trace and a reverse martingale, and A.3 with exactly the coupling restriction (A.4). Formalize the two distinct quantifier patterns of Appendix B. Check the trace convention, rank, action side, conjugacy type, infinities and all external hypotheses against the manuscript before marking any target complete.

## Acceptance standard

A target is complete only when its declared theorem matches the manuscript and all the mathematical inputs it uses are proved or imported from verified libraries. Intermediate theorems with explicit hypotheses remain useful and are listed separately. Do not add global axioms for missing analysis or geometry. After each change run `make check`, inspect the expanded statement and its assumptions, then commit the source, evidence and regenerated reports together. The checklist in `STATUS.md` gives the next obligation for each target.

### Measurability in Proposition 7.2

Use the two copies of G as one countable family of commuting sites. Write Z for a finite block in W and C for all the sites generating X_G ∨ Y_V outside Z. Duality gives H(Z | Q) = −H(Z | C). Exhaust C by finite sets, for which the tests are measurable. For a random subset U of W disjoint from Z, exhaust U by finite B and use
H(Z | Q ∨ B) = H(Z ∨ B | Q) − H(B | Q).
Thus conditioning on Q joined with any such U again gives a measurable value. Apply duality with U equal to the complement of Z in W to get H(Z | P). Repeat the finite difference and exhaustion with P to obtain the remaining error terms. This route uses countable site sets and avoids choosing a measurable dense family in random commutants. The Lean proof in EnlargementEntropy checks these steps for all four entropy terms, pointwise in the embedding, without any measurable selection hypothesis.
