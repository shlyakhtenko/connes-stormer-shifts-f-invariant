# The bounded Tomita argument in Section 3

## Verified in Lean

Let ξ be cyclic and separating, K the closed real orbit of the self-adjoint part of M, and P, Q the real orthogonal projections onto K and iK. Write C = P − Q, A = P + Q, B = 2 − A. The construction follows the Rieffel–Van Daele approach. See [Lurie, Lecture 32](https://people.math.harvard.edu/~lurie/261ynotes/lecture32.pdf), especially Propositions 3 and 6. The pinned Mathlib supplies the notion of a standard real subspace and its symplectic complement.

* RealOrbit through PolarFixed construct the polar conjugation J with J C = |C|, J |C| = C, Jξ = ξ. OrbitTransport proves naturality under state-preserving isomorphisms.
* SymplecticOrbit and DualPolar identify the real commutant orbit with the symplectic complement and give the same J for the commutant. The argument uses graphTest from the entropy formalization.
* DifferenceLift, DifferenceStar and BoundedEquation prove simultaneous lifting and the parameterized equation. For b self-adjoint in M′ and Re r = 1 there is x self-adjoint in M with norm at most ‖b‖ and

  2 C b C = conjugate(r) B x A + r A x B.

* DualEquation and CommutationTest reduce membership in M to commuting with the self-adjoint y in M′ solving 2 C a C = A y B + B y A for self-adjoint a in M. Only this family is required. The analogous test holds with M and M′ interchanged.

BoundedCommutant proves J M J = M′ for every cyclic separating vector (bounded_tomita_image). A unit vector gives a ModularModel via polarModel. PolarConjugacy proves transport of the action value and its center normalization.

## Recovery by an arcsine average

The offset identities, decay, disk contraction, holomorphic series, imaginary-diameter solutions, reflection and symmetry of each truncated arcsine average are now checked. See TomitaOffset through ArcTest. PolarReduction derives the full commutant identity and the modular model conditional on arcsineRecovery. ArcRecovery proves this limit for every standard subspace on a nonzero complex Hilbert space.

Put D = A − 1, F = |C| and X = J b J. The projection algebra gives F² = 1 − D², with F injective and commuting with D and J. Thus D is a self-adjoint contraction with no endpoint eigenvectors. For z = it and r = 1 + it the bounded equation becomes

  (1 + zD) x − (D + z) x D = F X F.

For |z| < 1 put k_z(d) = (d + z)/(1 + zd) and L_z = F(1 + zD)⁻¹. For real d in [−1,1] one has

  |1 + zd|² − |d + z|² = (1 − d²)(1 − |z|²).

Consequently k_z(D) is contractive. For vectors v with ∑ₙ ‖Dⁿv‖ finite, define

  G(z,v) = ∑ₙ k_z(D)ⁿ L_z X F Dⁿv.

The series is locally normally convergent in the disk. Iteration of the equation gives G(it,v) = xv because the remainder has norm at most ‖x‖ ‖Dⁿv‖. No regularity in t of the choice of x is required.

For any self-adjoint y in M′ and two such test vectors v,w, commutation of x and y and self-adjointness of x give

  ⟨y w,G(z,v)⟩ = ⟨G(−conjugate(z),w),y v⟩.

Here the inner product is linear in the second variable. Both sides are holomorphic in z and agree on the imaginary diameter. This places the good vectors on the series side in both terms. It avoids needing y to preserve the test domain or even needing the reduced family from CommutationTest.

Average on [−s,s], 0 < s < 1, against dμ(z) = dz/(π√(1−z²)). For |d| < 1 the substitution u = k_z(d) gives

  dμ(u) = √(1−d²)/(1+zd) dμ(z).

It follows that the truncated averages of k_z(d)ⁿ √(1−d²)/(1+zd) are bounded in absolute value by 1, uniformly in s, n and d. At d = ±1 the truncated integrands vanish. In the open interval the averages converge to the scalar moment mₙ = ∫ uⁿ dμ(u). Convergence is uniform on compact subintervals. Via continuous functional calculus this gives strong convergence to mₙ times the identity by first multiplying by F to suppress the endpoints, then using dense range. The uniform bound permits passage through the series on the test domain. Integrate before taking the endpoint limit since the operator norm bound for L_z alone need not be integrable against μ.

The averaged series therefore tends to ∑ₙ mₙ X F Dⁿv = Xv, by the scalar generating function ∑ₙ mₙ dⁿ = (1−d²)⁻¹ᐟ². One can use v in the range of F⁴ throughout. This range is dense, and sup over |d| ≤ 1 of |d|ⁿ(1−d²)² is O((n+1)⁻²), enough for norm summability and uniform convergence of the weighted scalar series. Symmetry of the truncated interval changes −z to z on the right side. Hence X commutes with y on a dense family of matrix coefficients. Apply the same reasoning to the commutant and use the common J to get equality.

Lean verifies the substitution (arcSub), uniform bound (arcMean_bound), weighted uniform convergence (arcUniform), and generating series including both endpoints (arcGeneratingClosed). ArcCalculus and ArcIntegral identify the operator integrals. ArcStrong extends convergence from the dense range of F to every vector using the uniform bound. ArcOperator sums the generating series in operator norm. ArcPair and ArcExpansion justify integration term by term on each truncated interval. ArcRecovery uses the summable majorant for the limit. The Lean integral uses the unnormalized weight, so its limit has a factor of π.

## Scope

This proves the commutant part of Tomita’s theorem. The modular automorphism group and the logarithm of a relative modular operator lie outside this argument. The GNS construction below handles faithful normal states on concrete von Neumann algebras. Section 5 has separate relative entropy obligations.

## Faithful normal states

GNSCoefficient proves normality of the vector functionals. PredualCluster and GNSBounded lift bounded weak operator limits. SelfAdjointDensity obtains simultaneous approximation on finitely many vectors by real Hilbert space orthogonality. SelfAdjointNet assembles these approximants into a strong net.

For a self-adjoint T in the bicommutant, the resolvents (i − T)⁻¹ are strong limits of contractions in the image. ResolventLift lifts this limit. When ‖T‖ < 1 the lifted resolvent multiplied by i is within distance 1 of the identity, so one can invert it in the original algebra. Scaling and decomposition into real and imaginary parts give the full image equality in GNSImage.

StateModel pulls the polar conjugation back along the GNS isomorphism. StateTransport and StateNormal prove naturality of the pairing and automatic normality of state-preserving isomorphisms. StateChannels proves both conditional limits and independence of the admissible channel and free generating set. StateConjugacy proves invariance of the raw value and transport of the normalized value. StateCenter gives the normalization formula with its exact domain.

## Eigenoperators

For c > 0 suppose ρ(bz) = c²ρ(zb) for every z. Put x = bΩ and y = b*Ω.
The real projections onto the self-adjoint orbit closure and its rotation send x to (x+y)/(1+c²) and (x−y)/(1+c²). Their difference exchanges cx and y with coefficient 2c/(1+c²). Positivity of its absolute value gives Jy = cx. Thus the canonical pairing at (a,b) is cρ(ab). StateEigenPair proves this for a single eigenoperator without a density or almost periodicity hypothesis. EigenFormCompare compares the formula with a concrete conjugation on that operator.

## Theorem 3.6

The product conjugation exchanges local matrix units with the square root of the ratio of their weights. Pinching by the central labels either preserves each unit or sends it to zero. Both cases satisfy the same identity. The product vector separates the full algebra and hence also the pinched algebra.

LocalGeneration constructs finite-block approximations converging against every normal functional. LocalPairExtension uses matrix units to test equality on each block. For a fixed first argument the two pairings are normal in their second argument, so equality on the retained units implies equality on the entire algebra. Restricting this equality along the center inclusion identifies both center terms. BernoulliState transfers the normalized formula to the canonical state construction and then to each state-preserving conjugate.

## Relative modular resolvents in Lemma 5.1

For an algebra B, vector v and positive reference functional ψ, take the real closure G of the pairs (xv, πψ(x*)Ωψ). The positive relation G*G allows a multivalued part. This avoids assuming that v separates B. For t > 0, project (a,0) onto the graph with second coordinate multiplied by √t. The first coordinate u uniquely satisfies (u,(a−u)/t) ∈ G*G.

For a = v the squared distance is ‖v‖² − Re⟨v,u⟩. Passing to the closure preserves the infimum. With ‖v‖ = 1 and t = (1−s)/s the kernel becomes (Re⟨v,u⟩−s)/(s(1−s)). Scalar integration gives −log λ for λ > 0. ModularProduct proves integrability and the identity between the two conditional entropy formulas for the trace and marginal product states. This step uses the resolvent integral. Passing through spectral integration and proving the general chain rule are separate obligations.

## Spectral identification

GraphContraction recovers G*G from U = (1 + G*G)⁻¹. RelativeRotation proves invariance of the graph under (i,−i), so U is complex linear. ModularContraction proves 0 ≤ U ≤ 1. For 0 < s < 1 and u in the spectrum of U, put b(s,u) = su + (1−s)(1−u). The scalar kernel is the derivative of log b(s,u). SpectralPencil and SpectralLogKernel express the resolvent coefficient through its continuous functional calculus.

On [1/(n+2), 1−1/(n+2)], integration gives log(1+nu) − log(1+n(1−u)). For u = 1/(1+λ), this converges to −log λ. The finite Araki value is defined by the limit of these bounded spectral logarithms. SpectralLogLimit proves convergence of the vector coefficients using integrability of the resolvent kernel, without a spectral gap. ArakiConditional specializes to products of the marginals and products with normalized trace, then proves duality and both sharp equality criteria. ArakiDirected transfers monotonicity and continuity from below. The unrestricted chain rule is still open.

## General conditioning

For matrix factors A and B commuting with one another and C, write δ(A,B,C) = H(A∨B | C) − H(B | C) − H(A | B∨C). For D = (A∨B∨C)′ duality gives δ(A,B,C) = −δ(B,A,D). Directed continuity thus reduces the full chain rule to δ ≤ 0 for finitely generated C. ChainSpectral gives an equivalent eventual inequality with arbitrary positive error for the three regularized logarithm coefficients.

WeightedProduct extends the diagonal reference calculation to a matrix factor over an arbitrary commuting algebra. If B and C are independent, diagonalize the B marginal and use the joint row weights pⱼ / dim(A), where dim(A) here means its matrix size. FactorChainIndependent then gives δ = 0. Duality covers independence of A and D as well. Neither proof requires a finite-dimensional exhaustion of C. Correlations on both sides are still allowed in the paper and remain the general case.

## Modular phases

Write χ(r,d) = exp(ir(log(1+d) − log(1−d))). For |d|,|e| < 1 the integral of χ(r,t) against

    √(1−d²) √(1−e²) / ((1−de+t(d−e)) √(1−t²)) dt

on [−1,1] equals χ(r,−d)χ(r,e) times the zeroth phase moment. Lean checks this by translating the arcsine integral by (d−e)/(1−de) and taking the limit of interior intervals. The zeroth moment is continuous and equals π at zero, so division works on a common neighborhood of zero. This scalar identity suggests the conjugation formula for the bounded Tomita integral. The operator argument below handles continuous spectrum.

The endpoint estimate phaseUniform is uniform for d in [−1,1] after multiplying the error by F(d) = √(1−d²). For fixed r the phase-weighted moments generate χ(r,d) times the zeroth moment. The normalized operator series phaseOpNormalized evaluates each real coordinate of χ(r,D)F⁴ for small r, where D is the Tomita offset. It converges in operator norm. This is one side of the proposed conjugation formula. The weighted integral below provides the other side.

## Strongly continuous unitary group

For every real r, phaseRegularized is the bounded operator P(r) obtained from the continuous complex function χ(r,d) F(d)⁴ by taking real and imaginary parts. The identity P(r)*P(r) = (F⁴)*F⁴ (stars denote adjoints) gives a well-defined isometry F⁴v ↦ P(r)v. Its continuous extension modularPhase is unitary, with inverse at −r. Multiplication of continuous functions proves P(r)P(s) = P(r+s)F⁴. Density then gives the group law. Joint continuity of the damped scalar function gives norm continuity of P, and approximation gives strong continuity of modularPhase.

This construction applies to general standard subspaces in the project without a spectral discreteness hypothesis. For a cyclic separating vector, the remaining issue at this stage is preservation of the algebra. The group law reduces this to small times.

Lean now checks polar_phase_symmetry and phase_normalizes_of_local_recovery. Conjugating the phase at −t gives the phase at t, so the reflected integral still tests commutation. The zeroth moment is real and nonzero near zero. The desired local limit phaseRecovery S r has target

    phaseMoment r 0 · ⟨w, U(−r) X U(r) F⁴ v⟩.

Given this limit near zero, bicommutation and subdivision into n equal steps give invariance for every real time. The following argument discharges the integral hypothesis.

## Algebra invariance proved

ArcWeightedIntegral and ArcPhaseIntegral pass the weighted integral through real functional calculus on compact subintervals, separately for the two real coordinates. ArcPhaseExpansion checks the resulting series for an arbitrary bounded insertion X. ArcPhaseRange proves operator norm convergence after multiplication by F⁴ and then strong convergence using the uniform bound 2π and density. The summable estimate on the vectors X F Dⁿ F⁴v allows passage to the limit term by term.

In BoundedModularInvariance, phase_recovery_near_zero combines this strong limit with the normalized moment series. For a von Neumann algebra M with cyclic separating vector, bounded_modular_invariance_iff proves for every r and every x

    U(−r) x U(r) ∈ M  ↔  x ∈ M.

The reverse implication uses the reflected integral and the forward implication uses the inverse time. No almost periodicity or discrete spectrum is assumed. This completes the invariance step for a single standard vector. Comparison of relative modular operators for different states and the general entropy chain bound remain separate tasks.

## Trace reference on the doubled space

Let ψ be the product of the normalized trace on a matrix factor and the vector marginal on its commuting conditioning algebra. For a cyclic separating vector v the closure G of the pairs (a v, πψ(a*) Ωψ) is standard in H ⊕ Hψ. Cyclicity comes from splitting each pair into its two coordinates in G + iG. Separation uses two different facts. The estimate ‖a v‖² ≤ d² ψ(a*a) excludes horizontal vectors. For the vertical axis, write ψ as a finite sum of vector states with vectors wᵢ and embed its GNS space isometrically into a finite direct sum via T. Every (x,y) in G satisfies

    ⟨b x,wᵢ⟩ = ⟨b v,(T y)ᵢ⟩    for b in the commutant.

Density of the commutant orbit of v excludes nonzero vertical vectors.

The projection onto iG at (x,0) is obtained from the projection onto G by negating its second coordinate. Thus (1 + D)/2 on the first column is exactly the relative graph contraction used for entropy. Theorem relative_log_column transports this equality through each continuous logarithmic cutoff. Theorem trace_standard_limit identifies the limiting coefficient with the site divergence. These results use a cyclic separating vector on the joint algebra. The full chain bound also requires a comparison of different references and a treatment of general vectors.

## Restriction to the first coordinate

A bounded intertwiner of two Tomita offsets intertwines their phase groups by continuous functional calculus on the regularized range and density. For a standard conjugate graph the projection onto the first coordinate commutes with the offset. Thus columnPhase is a strongly continuous unitary group on the original Hilbert space.

For two unitary families U and V with scalar right derivatives ia and ib at zero in the vector v, phase_rate_quotient gives the scalar derivative i(a−b) for U(t)V(t)*. Taking real parts shows that both squared vector increments are o(t). Cauchy–Schwarz then controls the mixed term. This proof does not require norm differentiability of either orbit. Identifying the individual rates with the site divergences and comparing the quotient for nested references remain open.

## Relative phase derivative

Trace domination gives a bounded map T from the reference GNS space to H taking πψ(a) Ωψ to av. With e = T* v, the graph satisfies Re ⟨v,x⟩ = Re ⟨e,y⟩ for (x,y) in G. The projections of (0,Ωψ+e) onto G and iG are (v,Ωψ) and (−v,Ωψ). Their difference puts (v,0) in the range of F by polar decomposition. This argument uses only domination and standardness of the graph.

For d in [−1,1], put u = (1+d)/2, F(d)² = 1−d² and Lₙ(d) = log(1+nu) − log(1+n(1−u)). The checked bounds for n ≥ 1 and t > 0 are

    F(d)² |Lₙ(d) − ℓ(d)| ≤ 4/n
    F(d)² ℓ(d)² ≤ 16
    F(d)² |χ(t,d) − 1 − it Lₙ(d)| ≤ 48 t² + 4t/n.

PhaseWindowCalc and PhaseCoefficient transport these bounds to operators and then to vector coefficients. For a test vector F y the limiting logarithmic coefficient gives the scalar right derivative after multiplication by i. The proof first sends n to infinity for fixed t and then sends t down to zero.

TracePhase proves trace_phase_rate for cyclic separating v on A ∨ C. For cyclic separating v on A ∨ N ∨ C, chain_upper_phase_iff reduces the desired upper entropy bound to a lower bound on the rate of U_joint(t) U_site(t)* by the divergence on N ∨ C. The smaller algebra need not have cyclic v in this formulation. The remaining comparison and the reduction from arbitrary states are open.

## Which algebra contains the quotient

RelativeSymmetry uses the squared distance remainder in graph_cost_split. If u in B is unitary and ψ is invariant under its conjugation, replacing each core element a by ua preserves its second squared norm. The minimum for ux bounds the transport error ‖P(ux)−uPx‖², where P is the relative contraction. The reverse inequality for u* forces the error to vanish. This does not require cyclicity or separation.

TracePhaseCentral transports commutation through the first column and proves that the trace phase commutes with the entire matrix site. Thus both U = U_joint(t) and V = U_site(t) commute with A. For M = A ∨ N ∨ C, trace_quotient_mem_iff proves

    U V* ∈ N ∨ C  ↔  U* y U = V* y V for every y ∈ M′.

The forward implication is direct. The converse uses (N ∨ C)′ = A ∨ M′. This isolates an equality of commutant actions which still needs proof. Membership alone would not yet identify the derivative on the smaller algebra.

## Two-row modular comparison

TwoRows and TwoRowOrbit define the two by two matrix amplification by commutation with the repeated commutant action. They check matrix entry membership, block insertion and criteria for a two-component vector to be cyclic and separating. Modular invariance of the off-diagonal matrix unit then gives an entry in the original algebra. The theorem modular_row_quotient extracts the product of the actions whenever the restrictions are known. StandardTransfer proves that if a map and its adjoint carry the corresponding standard real subspaces into one another, the map intertwines their modular phases. Constructing these maps for the joint and site references is still needed.

## Comparison with a finite sum of vector states

PairAction realizes the diagonal action on the original and GNS spaces as a von Neumann algebra. The coordinate intertwiners of finite_gns_columns determine the GNS block from the original block. ReferenceRows proves cyclicity and separation of the two rows under domination. RowCorners, CornerPush and CornerPull identify the ordinary and relative standard subspaces in the amplification, including the adjoint inclusions. ReferenceQuotient proves that the relative phase times the inverse ordinary phase belongs to the algebra.

TraceReference applies this to both trace references. Their actions on the commutant agree with the ordinary modular action. Consequently trace_quotient_mem proves U_joint(t) U_site(t)* belongs to N ∨ C for every real t, for cyclic separating v. This gives equality of its coefficients under the vector state and the site reference once one uses their agreement on N ∨ C. Identifying the rate still requires a change of source for the relative phases.

## Scalar rate in the site reference representation

ReferenceRate uses the product identity with the identity matrix in the first factor. The original vector and the site reference agree on N ∨ C, hence on each quotient. Theorem trace_quotient_reference_rate lifts the quotient to the site GNS representation with the exact scalar rate D_joint − D_site.

Next compare the same matrix unit on two columns in a three-row amplification indexed by the original, site and joint states. Modular invariance makes its transformed entry independent of the input column. On the original column it gives the quotient already constructed. On the site column the ordinary site modular group fixes the cyclic vector, so one needs the relative joint phase on the site cyclic vector. Restrict this to the subspace generated by N ∨ C and identify the smaller rate. The general vector reduction is still open.

## Finite matrix amplifications and fixed vectors

TwoRows now treats arbitrary finite index sets, with the previous Boolean specialization retained. FiniteRowsOrbit checks cyclicity and separation by row tests. FiniteRowComparison proves shared_modular_entry, which extracts one element of the algebra for all vectors satisfying the two indicated phase relations.

ModularFixed proves that the bounded offset kills any common vector in the self-adjoint orbits of the algebra and its commutant. Continuous functional calculus at zero and the regularized phase formula then give modular invariance of this vector. FiniteRowFixed applies this to one diagonal row selected by a self-adjoint commutant element. This is the fixed-vector step for the site column of the comparison.

## Three-state action

GeneratedCompression proves that a projection with an intertwining right inverse compresses the generated algebra into the algebra generated by the target representation, and records its action there. TripleAction defines the simultaneous action on the original Hilbert space and both GNS spaces. TripleCyclic proves cyclicity of the three-row vector by taking products of dense orbits. Separation requires identifying every element of the diagonal algebra by its two pairwise compressions.

## Three-state separation and the fixed site vector

TripleSurjective proves that each operator in the generated three-state algebra comes from one operator of the original algebra. Projecting to the two pairs determines the action on each pair, with agreement forced by the common original space. TripleSeparating uses both domination estimates and separation of the original vector to prove separation for all three rows. TripleFixed constructs the projection onto the site GNS summand in the commutant and proves that the modular group fixes the diagonal site vector.

## Change of source

FiniteCorner transports a relative graph into a finite matrix amplification using the self-adjoint pair of off-diagonal entries. The adjoint extracts these same entries. TripleInclusions and TriplePhase implement this for both reference states. ModularEntryApply evaluates a transformed matrix unit on a vector when only its inverse phase is known.

ChangeSource proves the coefficient identity at each real time. On the original summand the transformed entry acts as the joint phase times the inverse site phase. On the site summand the inverse phase fixes the diagonal vector. The entry therefore gives the coefficient of the full modular group on the off-diagonal site vector. ChangeRate transfers the derivative. In TraceTripleRate, trace_triple_rate proves the rate is D_joint − D_site for the actual product references. The remaining comparison with the smaller divergence must still be proved.

## The smaller graph does not need cyclicity

GraphTransfer compares real projections and the bounded resolvent along a map J carrying the smaller graph into the larger standard subspace with J* carrying it back. The projection argument also yields the required absolute range witness. GraphRate transfers the logarithm windows and proves trace_rate_transfer without any cyclicity hypothesis on the smaller algebra. OrbitExtension extends a norm-preserving map from a possibly nondense orbit by using the orthogonal projection onto its closure. RestrictedOrbit gives the adjoint formula from matrix coefficients. The two restricted orbit maps must still be assembled using the common partial trace.

## Chain rule for cyclic separating vectors

In CyclicChain, factor_chain_cyclic_separating proves
H_v(A ∨ N | C) = H_v(N | C) + H_v(A | N ∨ C)
for commuting matrix factors A and N commuting with C, provided the unit vector is cyclic and separating for A ∨ N ∨ C. There is no cyclicity hypothesis on N ∨ C and no approximation assumption on C.

CommonPartialTrace, RestrictedPair and TraceRestriction identify both adjoints using one partial trace. FinitePull and SmallerCorner show that the adjoint of the corner map lands in the smaller graph. SmallerRate transfers the smaller divergence to the same off-diagonal vector as TraceTripleRate. Uniqueness of the rate gives equality.

For general unit vectors it suffices to preserve the upper bound on joint divergence and lower semicontinuity for the other two terms as a faithful perturbation tends to the original state. The representation and passage to the limit remain open.

## Finite perturbations

MixtureLimit proves convergence of variational infima under finite perturbations. A lower bound follows by dropping the nonnegative perturbing costs. Testing each fixed operator gives the other direction. For mixtures realized by unit vectors the uniform logarithmic bound yields convergence of the divergence. MixtureChain proves that exact equality for such mixtures gives equality in the limit.

To realize the mixtures, use the original vector together with all joint matrix units applied to it, scaled to give total squared norm one. For positive mixing parameter the support in the amplified joint algebra should commute with the joint matrix factor, hence lie in the conditioning algebra. Compress to the intersection of the two closed orbits of the algebra and its commutant. Check preservation of each variational infimum using the compression of each test and the lift by the support projection.

## Support reduction

SupportedChain proves factor_chain_supported. It suffices that the support p of the vector in M = A ∨ N ∨ C belongs to C. On the intersection of the closed M and M′ orbits the vector is cyclic and separating for the algebra generated by compressions. The compressed algebras preserve the required joins. The cost of the compressed test x is the original cost of pxp, which does not exceed that of x. Strong-star approximation transfers the lower bound to the generated algebra. This proves equality of each variational infimum and each factor entropy. AmplifiedAlgebra identifies the diagonal amplification by commutation with matrix blocks over the commutant.

## Chain rule for arbitrary vectors

For the joint matrix factor of size d, amplify the representation and use the vector with components √(1−r)v and √(r/d)eᵢⱼv. Its norm is one. An operator in the amplified joint algebra annihilating this vector annihilates the entire orbit under the matrix factor by multiplication of matrix units. Hence the support lies in the conditioning algebra. Apply the support compression theorem, identify all three variational costs on the same amplification and take r down to zero. GeneralChain proves factor_chain_general without any partition approximation, cyclicity, separation or almost periodicity hypothesis.
