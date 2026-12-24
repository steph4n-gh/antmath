import QromBridge

/-!
# Axiom Audit for Track 2 QROM Formal Bridge

Every main theorem across all three bridge modules (31 theorems) is audited with `#print axioms`.
Expected result: ONLY standard Lean 4 axioms (subset of `{propext, Classical.choice, Quot.sound}`),
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool` / `native_decide`, and ZERO custom axioms.
-/

-- Bridge Theorem 1: EitherKEM (000024) + ZERO-QRAM Segment O2H (000103), Compact 1.40 MB & Walk Obstructions (17 theorems)
#print axioms QromBridge.EitherKEM.eitherkem_lwe_linear_security
#print axioms QromBridge.EitherKEM.eitherkem_combiner_linear_either_branch
#print axioms QromBridge.EitherKEM.Level1Attacker.Trun_le
#print axioms QromBridge.EitherKEM.eitherkem1_sizes_exact
#print axioms QromBridge.EitherKEM.segment_loss_bound_level1
#print axioms QromBridge.EitherKEM.eitherkem1_segment_coeff_lt
#print axioms QromBridge.EitherKEM.eitherkem1_discharge_secondary
#print axioms QromBridge.EitherKEM.eitherkem1_segment_end_to_end_discharged_J1
#print axioms QromBridge.EitherKEM.eitherkem1_segment_end_to_end_discharged_J20
#print axioms QromBridge.EitherKEM.thm_fo_walk_serialized_overflow_vs_segment
#print axioms QromBridge.EitherKEM.eitherkem1_walk_punif_violates_budget
#print axioms QromBridge.EitherKEM.onebit_detector_breaks_hybrid_uniformAt
#print axioms QromBridge.EitherKEM.eitherkem1_compact_sizes_exact
#print axioms QromBridge.EitherKEM.eitherkem1_compact_chernoff_failure_le
#print axioms QromBridge.EitherKEM.eitherkem1_compact_segment_coeff_lt
#print axioms QromBridge.EitherKEM.eitherkem1_compact_segment_end_to_end_discharged_J1
#print axioms QromBridge.EitherKEM.eitherkem1_compact_segment_end_to_end_discharged_J20

-- Bridge Theorem 2: 000013 Lattice VRF Adaptive-Reprogramming Barrier & 000094 Sponge Win (7 theorems)
#print axioms QromBridge.VrfSponge.vrf_cat5_orig_collapse
#print axioms QromBridge.VrfSponge.bernoulli_pow_upper
#print axioms QromBridge.VrfSponge.vrf_adaptive_reprogramming_t1_refutation
#print axioms QromBridge.VrfSponge.vrf_adaptive_reprogramming_cat5_and_cat1_barrier
#print axioms QromBridge.VrfSponge.sponge_proof_costs_exact
#print axioms QromBridge.VrfSponge.sponge_cat1_shake128_gt_inv2_4
#print axioms QromBridge.VrfSponge.sponge_cat1_shake256_pkhash_lt_inv2_132

-- Bridge Theorem 3: 000005 Sylvanite Four-Fold Obstruction & Statistical Ceiling Certs (7 theorems)
#print axioms QromBridge.Sylvanite.sylvanite_sqrt_vacuous_above
#print axioms QromBridge.Sylvanite.sylvanite_p192t_orig_vacuous
#print axioms QromBridge.Sylvanite.sylvanite_corguess_no_test_barrier
#print axioms QromBridge.Sylvanite.sylvanite_detecting_walk_false_alarm_overflow
#print axioms QromBridge.Sylvanite.sylvanite_finding_walk_grover_blowup
#print axioms QromBridge.Sylvanite.sylvanite_adaptive_reprogramming_barrier
#print axioms QromBridge.Sylvanite.sylvanite_p192t_stat_ceilings
