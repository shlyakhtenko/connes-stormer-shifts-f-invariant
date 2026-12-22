# Formalization status

Generated from targets.json and the Lean audit. The count includes 37 manuscript targets and two free-group supplements, Theorem 1.2a and Corollary 1.3a.

The project has 2970 checked Lean declarations.

All 39 targets are checked, including both appendices. The source is the 22 December 2026 manuscript. The general nonamenable cases of Theorem 1.2 and Corollary 1.3 use the Gaboriau–Lyons random embedding as an explicit hypothesis.

| Reference | Statement | Status | Depends on | Final declaration or outstanding work |
| --- | --- | --- | --- | --- |
| Theorem 1.1 | Base entropy is a conjugacy invariant | Checked | 3.6, 5.6 | Entropy.density_conjugacy_entropy |
| Theorem 1.2 | Ratio groups and extension of a conjugacy | Checked | 6.4, 6.6, 7.6 | Entropy.law_group_rigidity |
| Theorem 1.2a | Free group rigidity and lifting | Checked | 6.2, 6.4, 6.5, 6.6 | Entropy.free_group_rigidity |
| Corollary 1.3 | Binary bases | Checked | 1.2 | Entropy.law_binary_classification |
| Corollary 1.3a | Binary bases for free groups | Checked | 1.2a | Entropy.free_binary_classification |
| Lemma 2.1 | Monotonicity and change of generators | Checked | — | Entropy.tree_lemma |
| Proposition 2.2 | Exchange of the two exhaustions | Checked | 2.1 | Entropy.exchange_exhaustions |
| Lemma 2.3 | Sublinear errors on word balls | Checked | 2.1 | Entropy.sublinear_balls |
| Corollary 2.4 | Vanishing of a nonnegative sublinear error | Checked | — | Entropy.free_vanishing |
| Definition 3.1 | Generating channels | Checked | — | Entropy.generating_iff_net |
| Lemma 3.2 | Entropy of the left–right pairing | Checked | 3.1 | Entropy.state_channel_limits, Entropy.observation_coordinates, Entropy.state_fixed_observation |
| Theorem 3.3 | Independence of the generating channel | Checked | 2.1, 2.2, 3.2 | Entropy.state_channel_independence |
| Definition 3.4 | Normalization on the center | Checked | 3.3 | Entropy.state_normalization |
| Theorem 3.5 | Recovery of Bowen’s invariant | Checked | 3.4 | Entropy.bowen_all_channels |
| Theorem 3.6 | Full tensor product actions | Checked | 2.1, 3.2, 3.5 | Entropy.bernoulli_state_entropy |
| Lemma 4.1 | Local centralizer entropy | Checked | 3.2 | Entropy.centralizer_local_entropies |
| Corollary 4.2 | The left–right invariant on the centralizer | Checked | 2.3, 3.4, 4.1 | Entropy.centralizer_state_normalized |
| Lemma 5.1 | Conditional entropy over a von Neumann algebra | Checked | — | Entropy.factor_chain_general |
| Lemma 5.2 | Duality and the equality case | Checked | 5.1 | Entropy.araki_duality |
| Lemma 5.3 | Conditional information of sites | Checked | 5.1, 5.2 | Entropy.general_site_information |
| Theorem 5.4 | Complementary conditioning on the tree | Checked | 2.1, 5.3 | Entropy.general_variational_tree |
| Definition 5.5 | The abelian invariant | Checked | 2.1 | Entropy.tracial_abelian_formula |
| Theorem 5.6 | The product diagonal attains the supremum | Checked | 2.2, 5.4, 5.5 | Entropy.density_bowen_recovery |
| Lemma 6.1 | Local entropy in the conjugacy coupling | Checked | 4.1, 5.1 | Entropy.matrix_conjugacy_entropy |
| Proposition 6.2 | Cyclicity in the free group case | Checked | 2.2, 2.4, 5.4, 6.1 | Entropy.matrix_shift_cyclicity |
| Lemma 6.3 | The standard representation on an infinite set | Checked | — | Entropy.standard_coupling |
| Lemma 6.4 | Matching a homogeneous corner | Checked | — | Entropy.projected_corner |
| Theorem 6.5 | Ratio groups for free groups | Checked | 2.4, 6.4 | Entropy.density_shift_ratio |
| Proposition 6.6 | Lifting a conjugacy | Checked | — | Entropy.matrix_lifting |
| Lemma 7.1 | The averaged tree inequality | Checked | 5.3, 5.4 | Entropy.averaged_tree |
| Proposition 7.2 | Cyclicity on enlarged random images | Checked | 2.2, 2.4, 6.1, 7.1 | Entropy.enlarged_matrix_cyclicity |
| Lemma 7.3 | Compatible site projections | Checked | 6.3, 7.2 | Entropy.compatible_product_projections, Entropy.site_projection_supremum |
| Lemma 7.4 | Spectral support of the defect set | Checked | 7.3 | Entropy.site_spectral_support |
| Lemma 7.5 | Uniform tail variation | Checked | 7.3 | Entropy.uniform_tail_variation |
| Proposition 7.6 | Almost invariant probabilities on 𝔽₂ | Checked | 7.4, 7.5 | Entropy.product_reiter |
| Theorem A.1 | Stationary quantum couplings | Checked | 2.2, 3.2, 3.3 | Entropy.quantum_line |
| Lemma A.2 | Module dimension and conditional labels | Checked | 2.3, 5.1 | Entropy.module_dimension_araki |
| Theorem A.3 | Variational formula for the centralizer shift | Checked | 2.2, 5.4, 5.6, A.2 | Entropy.module_variational_formula |
| Examples B | Domain of the difference | Checked | 2.2, 2.3, 3.3, 4.2 | Entropy.domain_examples, Entropy.domain_label_gap, Entropy.domain_fixed_label_limit, Entropy.domain_conditional_transfer |
