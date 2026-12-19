import SpectralAKS

/-!
# Axiom Verification Audit for `SpectralAKS`

Runs `#print axioms` on every main lemma and theorem across Steps 1–4 to mechanically confirm
that every declaration depends ONLY on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`, with ZERO custom axioms and ZERO `sorryAx`.
-/

-- Mathlib SimpleGraph.induce bridges (Defs.lean)
#print axioms SpectralAKS.degIn_eq_induce_degree
#print axioms SpectralAKS.doubleEdgeCount_eq_two_mul_edgeCount
#print axioms SpectralAKS.combDensity_inducedFinGraph
#print axioms SpectralAKS.quadDensity_inducedFinGraph

-- Step 1: Lemma 1.1 & Proposition 1.2 (Interlacing.lean)
#print axioms SpectralAKS.lemma1_1_hereditary_interlacing
#print axioms SpectralAKS.lemma1_1_principal_submatrix
#print axioms SpectralAKS.lemma1_1_graph_interlacing
#print axioms SpectralAKS.lemma1_1_hereditary_interlacing_lower
#print axioms SpectralAKS.prop1_2_regular_quad_bound
#print axioms SpectralAKS.prop1_2_disconnected_counterexample

-- Step 2: Lemma 2.1 (ShiftedBW2.lean)
#print axioms SpectralAKS.hasFractionalCap_of_exact
#print axioms SpectralAKS.quadForm_shiftedMat_nonpos_on_orth
#print axioms SpectralAKS.lemma2_1_master_family
#print axioms SpectralAKS.lemma2_1_exact_sharp
#print axioms SpectralAKS.lemma2_1_unconditional_closed_form
#print axioms SpectralAKS.lemma2_1_closed_form_anti

-- Step 2: Theorem 2.2 (Peeling.lean)
#print axioms SpectralAKS.boxPolytope_isCompact
#print axioms SpectralAKS.exists_maximizer_F_sh
#print axioms SpectralAKS.F_sh_concavity
#print axioms SpectralAKS.kkt_optimality
#print axioms SpectralAKS.concave_peeling_descent
#print axioms SpectralAKS.theorem2_2_peeling_halting
#print axioms SpectralAKS.theorem2_2_shift_removal

-- Step 3: Unconditional Probabilistic Bridges P1 & P2, Lemmas 3.2–3.3 (BernoulliBridges.lean)
#print axioms SpectralAKS.hoeffding_bernoulli_mgf
#print axioms SpectralAKS.bernWeightOn_hoeffding_lower
#print axioms SpectralAKS.lemma3_2_bernoulli_cap
#print axioms SpectralAKS.bernWeightOn_chernoff_lower
#print axioms SpectralAKS.bernWeightOn_chernoff_upper
#print axioms SpectralAKS.lemma3_3_bernoulli_rounding

-- Step 3: Lemma 3.1, Turán, & Locked Constants (DensityIncrement.lean)
#print axioms SpectralAKS.lemma3_1_density_increment
#print axioms SpectralAKS.turan_indep_set
#print axioms SpectralAKS.C_sp_bounds
#print axioms SpectralAKS.a_prime_lower_bound
#print axioms SpectralAKS.claim_x_div_log_3x
#print axioms SpectralAKS.n0_implies_thm1a_hypotheses
#print axioms SpectralAKS.n1_implies_thm1b_bounds

-- Step 3: Full Unconditional Theorem 1 (Theorem1.lean)
#print axioms SpectralAKS.core_extract_from_discrete_cap
#print axioms SpectralAKS.theorem1a_dense_nonasymptotic
#print axioms SpectralAKS.theorem1a_dense_n0
#print axioms SpectralAKS.theorem1a_zero_increment
#print axioms SpectralAKS.theorem1b_spectral_dichotomy
#print axioms SpectralAKS.theorem1b_unconditional_bound
#print axioms SpectralAKS.theorem1b_beta_half

-- Step 4 (Bonus): Theorem 2(a) Deterministic Paley Join (PaleyJoin.lean)
#print axioms SpectralAKS.paley_srg_spectrum_bounds
#print axioms SpectralAKS.theorem2a_paley_join_spectrum
