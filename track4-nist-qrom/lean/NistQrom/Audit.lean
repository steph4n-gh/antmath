import NistQrom

-- =========================================================================
-- Axiom Audit for Moonshot Theta-NIST (`track4-nist-qrom/lean`)
-- Every audited theorem MUST depend ONLY on subsets of
--   {propext, Classical.choice, Quot.sound}
-- with ZERO `sorry`, ZERO `axiom`, ZERO `Lean.ofReduceBool` / `native_decide`.
-- =========================================================================

-- RatMath core theorems
#print axioms NistQrom.finSumInt_sq_le_mul_finSumInt_sq
#print axioms NistQrom.finSumNat_sq_le_mul_finSumNat_sq
#print axioms NistQrom.binom_mul_fact_eq_fall
#print axioms NistQrom.binom_mul_fact_le_pow
#print axioms NistQrom.hockey_stick_identity
#print axioms NistQrom.NNRat.sqrt_add_sq_le_of_le_one

-- Breakthrough 1B: Zero-QRAM FAEST' Quantum Message Binding
#print axioms NistQrom.polyDeg2_distinct_at_most_two_roots
#print axioms NistQrom.polyDeg2_meeting_prob_le_two_div_pow
#print axioms NistQrom.compressed_oracle_step_norm_six_p
#print axioms NistQrom.compressed_oracle_step_norm_six_p_sharp
#print axioms NistQrom.pascal_amplitude_induction
#print axioms NistQrom.heavy_polynomial_hockey_stick_tail
#print axioms NistQrom.heavy_polynomial_union_tail_even
#print axioms NistQrom.heavy_tail_lt_invTwoPow
#print axioms NistQrom.combined_qbind_lt_half
#print axioms NistQrom.faest_prime_qbind_128_cert
#print axioms NistQrom.faest_prime_qbind_192_cert
#print axioms NistQrom.faest_prime_qbind_256_cert

-- Breakthrough 1A: 000008 Selection Signatures QROM + Deterministic FAEST Counterexample
#print axioms NistQrom.formT_decoy_bijection_and_pub_invariance
#print axioms NistQrom.f2_hyperplane_kernel_embedding
#print axioms NistQrom.f2_kernel_embedding_of_le
#print axioms NistQrom.formV_sditH_kernel_dimension_lower_bound
#print axioms NistQrom.formV_sditH_pub_invariance
#print axioms NistQrom.phi_sharp_le_two_div_sqrt3
#print axioms NistQrom.phi_sharp_sharp_at_one_third
#print axioms NistQrom.geometric_inspection_step_bound
#print axioms NistQrom.selection_qrom_master_algebraic_param
#print axioms NistQrom.selection_qrom_master_algebraic
#print axioms NistQrom.selection_qrom_sharp_reprog_comparison
#print axioms NistQrom.sdith3_qrom_safe_cert
#print axioms NistQrom.mqom3_onetree_qrom_safe_cert
#print axioms NistQrom.mqom3_corrtrees_naive_ahu_collapse
#print axioms NistQrom.mqom3_corrtrees_clock_o2h_detection_cert
#print axioms NistQrom.mqom3_corrtrees_clock_o2h_search_cert
#print axioms NistQrom.mqom3_corrtrees_amplified_segment_detection_cert
#print axioms NistQrom.mqom3_corrtrees_amplified_segment_extraction_cert
#print axioms NistQrom.shake256_000094_sq_lt_invTwoPow
#print axioms NistQrom.seed_search_lt_invTwoPow
#print axioms NistQrom.seed_search_128_vacuous_at_2_61
#print axioms NistQrom.mpc_stream_aes_ctr_vs_shake256_000094_cert
#print axioms NistQrom.deterministic_faest_backward_teleportation_exact
#print axioms NistQrom.faest_secret_rho_lifts_to_2_50
