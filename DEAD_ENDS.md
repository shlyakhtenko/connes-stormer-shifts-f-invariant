# Dead ends and unsuccessful attempts

Append entries in date order. Keep resolved failures for future reference. Distinguish an unsuccessful proof strategy from a missing dependency or a tool failure.

## 2026-12-20 · Sections 3 and 4 · Open dependency

The isolated Tau Ceti package could not build. Running `lake build` in `tauceti/` failed while downloading Lean 4.38.0-rc1 because github.com could not be resolved. The checked core uses Lean 4.30.0. The matrix adapter has no local proof audit. Revisit when the matching toolchain and dependencies are available. See TAUCETI.md for the specific declarations and scope.

## 2026-12-20 · Lemma 3.2 · Insufficient hypothesis

The partial-trace data processing theorem reviewed in Tau Ceti requires two positive definite matrices. Joint densities in this paper can be rank one and singular. Applying that theorem directly would leave a gap. Use semidefinite strong subadditivity for the relevant entropy comparison and separately prove the channel reduction. Do not assume faithfulness of the joint density.

## 2026-12-20 · Verification · Resolved

A restored checkout below a parent directory named .lake failed with “No declarations found”. The audit filtered out any file with .lake anywhere in its absolute path. Restricting the exclusion to paths relative to the audited package fixed the error. The restored checkout passed verification at commit 5b2eb2f.

## 2026-12-20 · Progress page · Open infrastructure issue

The private site Git host did not resolve. Local browser preview also rejected the file URL. The self-contained HTML, links and status checks are available locally. Browser rendering and deployment remain unverified. Neither is required to build the Lean proofs.

## Entry format

Date and target · status
Attempt and relevant file or declaration
Observed failure and evidence
What remains valid and when to revisit

## 2026-12-20 · Background execution · Paused

The local task scheduler returned a Codex app request failure when asked to continue this work in the current checkout. No local schedule could be confirmed. A separate cloud task has no confirmed access to this Mac checkout and its compiled Lean dependencies. The source and audit remain intact at 27 checked declarations. Resume only on Dima’s instruction.

## Lemma 2.1 · Recursive insertion · Resolved

A recursive proof using the section variable A kept A fixed in the recursive call. Lean then required a strict decrease of the same cardinal difference. Binding the smaller set explicitly in the theorem and using the measure |B| − |C| permits recursion on C ∪ {x}. The resulting rooted_chain applies to any real-valued functional, including a slice of the two-copy functional.

## Background execution · Resumed in chat

Dima requested that the work continue in this chat. The scheduler remains unused.

## Lemma 2.1 · Change of free generating set · Paused

At 2c29a94 the one-copy and two-copy rooted monotonicity results, the ball limit, the singleton bound and the diagonal infimum identity all pass the audit. The full lemma still requires the unrooted form and invariance under changes of free generators.

The pinned Mathlib checkout contains Nielsen–Schreier (subgroups of free groups are free). That conclusion does not give generation of the automorphism group by elementary Nielsen moves. The exact result was located in Tau Ceti v4.38.0-rc1, module TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem, declaration TauCeti.FreeGroup.elementaryNielsenSubgroup_eq_top. Its tagged source covers finite generator types.

Running `lake env lean --version` in tauceti failed while fetching Lean 4.38.0-rc1 because github.com could not be resolved. The local 4.30.0 core cannot import the compiled objects of a different Lean release. No unproved hypothesis was added.

After Dima approves resumption, test a unified Tau Ceti toolchain with network access or consider backporting the Nielsen modules to 4.30.0. The comparison for elementary moves must also be proved. Work on Proposition 2.2 for a fixed free generating set does not require Nielsen generation.

## Resumption · Local proofs only

Dima opted to build the missing mathematics locally. Removed the separate package and its unverified adapter from the active tree. The old dependency failures are historical. The core stays on the existing Mathlib pin.

## Lemma 2.1 · Strict descent fails for a single Nielsen move

The proposed induction would replace a generator by a product of two distinct signed generators and strictly reduce the sum of reduced lengths. Permutations and inversions preserve this sum.

In rank three take x = ca⁻¹, y = ab, z = b⁻¹c⁻¹a. These form a basis with inverse a = xyz, b = (xyz)⁻¹y and c = x(xyz). The signed words are ca⁻¹, ac⁻¹, ab, b⁻¹a⁻¹, b⁻¹c⁻¹a and a⁻¹cb. Two from distinct generators have at most one common initial letter. Hence a product cancels at most one pair and has length at least the larger input length.

Run `python3 scripts/check_descent.py` to verify both compositions and all 24 ordered signed products. Uppercase letters denote inverses. The minimum length change is zero. This is a separate computational check outside the Lean audit.

Replacing x by xy = cb preserves length. Now replacing z by (cb)z = a shortens it. The obstruction concerns strict descent at each step only. A possible next proof is to minimize total length over the entire elementary orbit, then choose among minimizers to control half-word cancellations. The required tie-breaking lemma is open in this project.

### Resolution of the local tie

Order vertices by length, breaking ties lexicographically. For each signed word count the equal-length words preceding its first half, rounded down, and add this count for its inverse as well. Minimize the sum of these scores among tuples of minimum total length. In Peak.lean, improve shows that a pair of descending edges with distinct generator indices improves one of these two costs. The opposite orientations are covered by opposite_peak. This eliminates the need for strict length descent at every move.

## Lemma 3.2 · Product spectra

Identifying ordered eigenvalue lists entry by entry is unreliable because the product order need not be the eigenvalue order. Product.lean uses the multiset of roots of the characteristic polynomial instead. Expanding Finset.sum with unrestricted simplification hit the recursion limit. Mapping the scalar entropy function over the multiset before taking its sum avoids this loop.

## Lemma 3.2 · Amplification of rectangular Kraus maps

A rectangular Kraus operator cannot be multiplied directly inside the square CStarMatrix algebra over the target. Instead insert the identity as a sum of rank-one projections on the source. Each resulting term factors through a single row and is a square Gram matrix over the target. This also avoids identifying the order on block matrices with the order on a flattened matrix.

## Lemma 3.2 · Order on finite direct sums

Using the spectral order directly for a product of matrix algebras gave a type mismatch in the amplified projection. Lean inferred the pointwise order on dependent functions, and the two orders were not definitionally equal. Instead, factor each positive component as a star square and assemble the factors pointwise. This supplies the star order for the existing pointwise order.

## Theorem 3.3 · Passing between the two limits

The initial proof using local Tendsto terms followed by congruence compiled with an incomplete-declaration warning. The independent axiom audit rejected paired_channel_independence because of sorryAx. A second version using an explicit eventual equality had the same problem. Only accept this step after inspecting the dependencies and rerunning the audit.

Printing the elaborated declaration exposed an unresolved index inside FreeGroup in the section variables. Replacing local notation there with the explicit type FreeGroup ι resolved the issue. The new proof factors out one_sided_limit. The individual axiom check then listed only propext, Classical.choice and Quot.sound.

## Lemma 3.2 and Theorems 3.3, 3.5 · Variance of predual coordinates

Through commit d32df40 the proofs used the conjugate-linear isometry notation from Mathlib's WStarAlgebra.exists_predual. With that convention the map a ↦ e.symm a w is conjugate-linear. Equating it with the linear coefficient ⟪ξ, π(a)ξ⟫ contradicts evaluation at i times the identity. The earlier axiom checks could not detect inconsistent hypotheses. This became apparent when realizing the coefficients by integration on L².

Use a complex-linear isometry from the dual to M throughout. The conjugate-linear convention can be converted by composing with the adjoint on M. When changing predual conventions, verify a nonzero model and the scalar law before using a conditional result.

## Theorem 3.6 · Typeclass search on the closed span of vector forms

Constructing the Riesz operator on the dual of the closed span first failed in the typeclass search for the inherited norm and seminormed group. Increasing the heartbeat limits alone still produced a timeout at 700,000 heartbeats and left the norm on the strong dual unresolved. The working proof names the inherited Submodule.normedAddCommGroup and Submodule.normedSpace instances locally and exposes the submodule as an abbreviation. Reuse these instances when forming the dual. Revisit the shorter implicit version if a later Mathlib can infer both on this nested subtype.

## Theorem 3.6 · Specializing the shift too early

The first matrix_shift_value proof constructed the GNS representation, translated charts and modular model directly over FreeGroup ι and rewrote the action value in the same theorem. Lean timed out at whnf after 2,000,000 heartbeats. The group-independent construction matrix_shift_data checks separately at a limit of 650,000. Keep the free-group calculation separate and specialize only once the operator data are available. Revisit a combined proof if profiling identifies a cheap reduction of the concrete types.

Separating the data alone still timed out at 700,000 heartbeats in the free-group statement. Abstracting the value calculation over an arbitrary concrete von Neumann algebra and grouping the two conclusions in MatrixShiftValues resolved it. The specialized theorem matrix_shift_normalized builds at 600,000 heartbeats.

## Theorem 3.6 · Checking the restricted model directly in the product GNS space

Combining the restriction, the representation on the pinched algebra, the matrix charts and the density transfer directly in pinched_shift_data timed out in the Lean kernel after 537 seconds with a 1,600,000 heartbeat limit. The same construction over an abstract representation pinched_model_data checked at a 550,000 heartbeat limit. Keep these calculations abstract and specialize them through a separate theorem. Revisit the monolithic proof only if Lean can avoid repeated reductions of the concrete subtypes.

The divided proof specializes successfully in 48 seconds. Directly unpacking the nested existential with local let bindings inside pinched_shift_value then caused an unknown free variable diagnostic. Refactoring only the final numerical equation did not resolve it. Naming the whole proposition PinchedValueStatement, unfolding it and reducing its let bindings before unpacking the witnesses worked.

## Theorem 3.6 · Direct-sum coordinates

Using SumCoordinates as the module name for the change of eigenbasis caused Lake to report an import cycle through SumIndependence. The name was already used by the finite-dimensional channel construction. Restored the original module from the audited commit, checked it against Git, and separated the density calculation into SumEigenbasis. Keep the eigenbasis calculation downstream of the channel construction.

## Theorem 3.6 · Rewriting the three entropy values on the dependent sum

The first combined proof exceeded 1,200,000 heartbeats at the rewrite of the summand weights on the product GNS space. A second rewrite of the word-state identity also failed to match the displayed term. Proving the entropy substitution for an arbitrary finite alphabet and representation in sum_values_of_block, then composing the word-state equality by transitivity, let the full statement elaborate without increasing the limit.

## Corollary 4.2 · Normalizing directly on the product representation

The direct proof of centralizer_shift_normalized timed out during weak-head reduction at 1,250,000 heartbeats. The smaller theorem vn_spectral_values exposed two issues hidden by the timeout. Normalization needs the same decision procedure for the scalar/rank-one disjunction on both sides, and the infinitude of the free group must be supplied. Passing the decision instance explicitly and deriving infinitude from the growth of word balls let the factored proof check at the original limit. Keep the concrete representation out of the normalization calculation unless the elaborator can resolve both steps separately.

## Lemma 5.1 · Choice of scalar trial operator

For the cost ‖v − xv‖² + t ψ(xx*), the trial x = t/(1+t) gives (1+t³)/(1+t)² on unit states. Lean reduced the proposed equality to the false identity 1+t³ = t+t². The minimizing scalar is 1/(1+t), giving t/(1+t). The two trials interchange when the defect term carries the weight t.

## Lemma 5.2 · Choosing eigenbasis coordinates

In rotated_unit, leaving the ambient algebra implicit in the eigenbasis automorphism exhausted the default 200,000 heartbeats in weak-head reduction. Specifying the full matrix algebra and setting a local 750,000 heartbeat limit allowed Lean to reach the off-diagonal calculation. Simplifying the diagonal sum also requires the reversed inequality j ≠ i. No spectral gap or faithfulness assumption was needed.

## Theorem 5.6 · Local notation in dependent section variables

PartitionUpper used local notation for the free group and its finite subsets inside later variable commands. Increasing the heartbeat limit did not solve the resulting type mismatches. One intermediate build even returned success with a placeholder warning. Printing the declaration showed a placeholder in the generator type and the axiom check confirmed sorryAx. The source contained no explicit hole. Use the full types in the binders, derive countability from injectivity of toWord, and inspect the transitive axiom list before accepting this proof. Revisit the shorthand only if the printed binders agree.

## Theorem 1.1 · Module name collision

I initially used Recovery for the conjugacy argument. This replaced the probability recovery module locally and broke Bernoulli.lean at probability_value. I restored the original file exactly from Git, moved the new argument to RestrictConjugacy and added a path check to my module creation helper. Keep these two modules distinct.

## Lemma 6.1 · Unfolding the entire product representation in the limit proof

When I applied modular_normal directly in centralizer_entropy_law, Lean exhausted one million heartbeats in weak-head reduction. The problem occurred inside the normality proof after the finite-block formulas had elaborated. I extracted vn_exhaust for an arbitrary concrete algebra and its modular model. The concrete theorem then checked using this lemma. Keep the GNS implementation out of the general exhaustion argument.

## Proposition 6.2 · Implicit free group channel families

In FreeCoupling the section variables for the two channel families did not elaborate reliably through a local notation for the free group. Making the group parameter of LocalEntropyLaw explicit alone still left the channel projections unresolved in the proof. Binding both families on the theorem with the explicit FreeGroup type fixed the problem. The complete module passed the axiom audit.

## Proposition 6.2 · Reindexing joins of site algebras

In sites_map, rewriting with sites_image and then using congruence on both joins exhausted 200,000 heartbeats during reduction. The proof only needs an equality between sets of indices. Applying congrArg to sitesJoin W with the set equality supplied directly by Finset.mem_map compiled at the original limit. Revisit the broader rewrite only if the join representation changes.

## Lemma 6.4 · Pulling back a compressed element

After three uses of map_mul, rewriting θ (θ.symm e) failed because the goal displayed θ.toRingEquiv. In pullback_corner, change restores the star algebra equivalence in the goal before applying θ.apply_symm_apply.

## Theorem 6.5 · Reversing existentially chosen actions

Applying matrix_shift_matching with the bases interchanged gives a new existential pair of actions. Its statement alone gives no reason that the original inverse conjugacy intertwines that pair. The revised proof fixes both actions through presentedAction, then proves cyclicity and matching for those actions. Reversing the pair now uses the same two actions. A uniqueness theorem for the chosen actions would also suffice, but is unnecessary.

The expression Units.val_prod failed because the pinned Mathlib has no declaration with that name. Applying map_prod to Units.coeHom and then NNReal.coe_prod verifies the product calculation.

## Lemma 6.4 and Proposition 6.6 · Retaining support idempotence

The first matchedCorner conclusion recorded both products of each operator with its adjoint but omitted idempotence. Equal products by themselves allow a common rescaling of both operators. The step v(v* v) = v needs the support projection identity. The revised statement retains both idempotences by transporting matrix-unit identities through θ. All dependent theorems were rebuilt.

## Proposition 6.6 · Ordering partial isometries

Putting the extension preorder directly on an operator subtype collided with inherited order instances. Lean failed to identify the strict order and the maximality predicate. PartialLink now carries the operator and support conditions in a separate structure. Its order compares pairs of equations preserved by weak limits. This gives the upper bound without asserting joint weak continuity of multiplication.

## Proposition 6.6 · The phase at the identity

Arbitrary choices of lifts need not give a normalized cocycle. The cocycle identity only forces a(1,g) = a(g,1) = a(1,1). Using (1,1) for the identity of the extension would therefore require an extra normalization step. CircleSplit uses (1,a(1,1)⁻¹) and embeds the circle with this same correction. Lean also reported an explicit-boxing compiler panic during the first failed build. Qualifying the unit rewrites and marking the constructions noncomputable gave a clean build.

## Proposition 7.6 · Measurability of the conditional selection

Specializing joint measurability by composition directly at a fixed embedding exhausted both 200,000 and 1,200,000 heartbeats during definitional equality checks. Unfolding stripLaw and factoring through the explicit measurable map from subsets of G to subsets of the free group lets Lean apply measurable_uniform_indices directly.

## Lemma 6.3 · Tensor completion

Rewriting the inner product of two completed elementary tensors directly inside the cyclic subspace proof failed to match Completion.inner_coe and exhausted 1,600,000 heartbeats unfolding instances. Proving tensor_gram_unitary for arbitrary inner product spaces first allows the same rewrite and leaves the application to the two orbit closures with just the Gram identity and density to check.

## Sections 3.3–3.6 · Modular conjugacy

The Gram matrix argument for a cyclic state isomorphism supplies the implementing unitary. Its construction only uses the left action, so it leaves the intertwining of modular conjugations unproved. Comparing eigenvectors on both sides initially required a second density hypothesis. For an eigenoperator a of ratio c², Tomita symmetry makes J(a*ξ) − c aξ orthogonal to every c xξ + J(x*ξ). The dense range of this map on the target therefore suffices. The general proof still needs a construction of that range property and an argument for sources without dense eigenoperator spans.

In Lean, expanding the linearity proof of this map with smul_comm in simp reached the recursion limit. Writing it as a sum of the two flipped linear actions evaluated at ξ avoids that expansion.

## Section 3 · Extending commutation in the almost periodic case

Approximating aξ in norm by eigenoperator vectors alone does not control a*ξ. The adjoint enters the second side of the commutation identity when it is tested against eigenvectors. Requiring the eigenoperators to generate the full algebra as an extra hypothesis proved unnecessary. Project the pair (aξ, Ja*ξ) onto the closed span of (v, cv), where v has eigenvalue c². The two residual components have coefficients r and c r against each such v, while orthogonality gives (1+c²)r = 0. This gives simultaneous approximation in the graph norm. A proof beyond pure point spectrum will need a replacement for the separation of vectors by eigenvectors.

## Section 3 · Rieffel–Van Daele bounded construction

The pinned Mathlib StandardSubspace file supplies the real subspace and symplectic complement, and lists the Tomita theorem as a TODO. Taking CFC.sqrt of the square of the real-linear difference of projections directly failed at the StarOrderedRing instance for real bounded operators. The square commutes with multiplication by i, so TomitaSquare instead bundles it as a positive complex-linear operator. RealCommute proves that its positive square root commutes with every bounded real-linear map commuting with the square, by continuous functional calculus induction. This includes the original difference and both real projections.

## Section 3.6 · Import order and the canonical pairing

Importing the GNS state comparison into the finite-block construction creates a cycle. StateModel uses GNSCoefficient, whose imports run through PolarChannels, ChartLimits, GeneratorChart, RegularTrace and FiniteBernoulli back to the block construction. In particular the earlier ModularModel witness alone conceals the matrix-unit identities needed later. Retain separation and determination of normal functionals by eigenoperators in EigenDetermines. Apply the general comparison after constructing the product action. Moving the state comparison earlier would require separating the GNS and chart imports first.

## Section 5.1 · Three simultaneous representations

The first proof of surjectivity for the threefold diagonal action relied on definitional equality of nested WithLp projections. The kernel timed out at 800,000 heartbeats after 397 seconds. Splitting the two compressions localized the cost to dropping the middle summand. Replacing continuous linear map compositions with structures defined directly on the nested product also timed out on the projection itself. Keep the cyclicity proof separate so it does not have to recheck these reductions.

Resolved by proving the first and second coordinate formulas separately in TripleSurjective, then using product extensionality before rewriting. This avoids reducing a nested continuous linear map to a pair in a single kernel comparison. The full module built in 12 seconds with a 160,000 heartbeat limit.

## Lemma 7.5 · Inline variation bound

Lean failed while elaborating the full nested product representations and event bound in UniformTailVariation at line 24 with “unknown free variable _fvar.10676”. Naming the ambient algebras and factoring the simultaneous estimates on measurable tests valued in [0,1] into uniformExterior worked. ExteriorVariation derives the event bound with the same uniform quantifiers. Revisit the inline form only with a smaller reproducer or a change in elaborator behavior.

## Corollary 1.3 · Group parameter of the conjugacy predicate

Reusing ShiftConjugate in the binary classification failed at LawBinary.lean line 29. The predicate in RestrictConjugacy requires a FreeGroup action, while the supplied law lives on an arbitrary countable group. The general statement expands exactly the same existential, equivariance and state-preservation clauses. Reuse the named predicate only after generalizing its group parameter.

## Appendix B · Scalar action and conditional comparisons

DomainExample initially used the local group notation in a section variable declaration. Printing domainUndefined showed a missing generator type, just as for Theorem 5.6. The action binders now use FreeGroup ι explicitly. Revisit the shorthand only if the printed type and transitive axiom audit both pass.

For the second exchange, monotonicity of joint conditional entropy under enlargement of the label block does not alone compare two differences. Both the minuend and the subtrahend decrease. DomainExchange uses strong subadditivity for the Y increment separately. A direct comparison would require control of that increment.

## Appendix A.2 · Traces of pinched projections

Weak convergence of the pinched projections alone would not imply convergence of their entropy. The trace identity for the second moment replaces the moving second factor by the fixed projection e. ModuleLabelCluster uses normality only against fixed elements. ModuleLabelEntropy bounds the trace of the entropy between log t + 1 − t Tr(a²) and log t. Revisit direct continuity only with stronger convergence.
## A.1 · Offset family elaboration

Leaving the offset site units and block channels implicit in mean_family_shift and passing the channel before the word identities led to an argument mismatch followed by a timeout at 1,500,000 heartbeats in StationaryOffsets. Supplying the units and channels explicitly and putting the identities first verified at the same budget. The offset parameter is reindexed by addition in ZMod n.

## A.1 · Two weighted summands

In BinaryBlockEntropy, tactic proofs by cases for the local Fintype and DecidableEq instances on the two fibres of a Boolean family elaborated but failed in the kernel. The generated auxiliary declarations abstracted away the local definition of the family and no longer had the required dependent types. Explicit Bool.rec terms with the dependent motive work. Reconsider tactic-generated instances if the auxiliary declaration issue is fixed.

## A.1 · Comparing generator charts

Inferring all four conclusions of chart_pairing_limits directly in an obtain pattern timed out at 1,500,000 heartbeats, even with the generation proof in scope. Specifying the conjunction before applying the theorem and supplying model_normal last compiled in eight seconds. Keep the explicit type unless elaboration of the predual improves.

## Appendix A.2 · Avoiding a joint model for the rate

The first rate proof via domain-independent submodularity required a joint approximation not supplied by an arbitrary finite factor. The rank assumption and monotonicity suffice, since each expansion contains its original set. ModuleLabelJensen proves the needed monotonicity via a finite partition of unity of approximate supporting tangents. The rate argument now uses no approximating matrix factors. Use module_dimension_from_joint only where such a joint model has independently been constructed.

## A.1 · Compressed Gram operators

Recovering the joint coefficient with an implicit adjoint_inner_right term timed out at 1,200,000 heartbeats in JointChannel. Unfolding the local composition of the two Gram operators and rewriting comp_apply before adjoint_inner_right compiled. No extra regularity of the coupling was needed. In JointRecovery the GNS representation is written out in the section hypothesis because a local notation there produced a declaration warning. The revised file built without that warning.

## A.2 · Passing from graph closure to the bounded density

The norm estimate via spectrum.norm_le_norm_of_mem requires a nontrivial Hilbert space. Lean reported a missing NormOneClass in ModuleLabelLog. Splitting off the subsingleton case makes the convergence proof valid in every dimension. ModuleLabelGraph uses the variational identity on the graph closure, avoiding a choice of conjugate-linear extensions.

### A.3, tensor-site law
Declaring the tensor system in a section variable through a local notation for the free group made the base equivalence inaccessible. Adding an explicit include triggered a skipped proof warning in ModuleVariationalLaw.lean. Use the explicit FreeGroup parameter in that variable declaration. Revisit shorthand only if the elaborator and the axiom audit both accept it.

### Appendix B · specialisation to the centralizer

The direct proof of domain_product_example reached 4,000,000 heartbeats during weak-head normalization when the trace argument was elaborated inside the infinite product GNS model. The separate domain_trace_product lemma works for a general represented tracial algebra. The final proof specializes it only after the covariance, block and trace identities are available. The split proof elaborated at 900,000 heartbeats. Revisit inlining only if reduction of the concrete representation becomes inexpensive.
