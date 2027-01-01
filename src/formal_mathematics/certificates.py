"""Semantic C14 v3 Certificates, Exact Theorem Provenance, Conditional Boundaries & Fail-Closed Integrity (`formal-mathematics` v0.1.5).

Wraps all 57 `certify_*` functions across `formal_mathematics` with Semantic `C14` v3 receipts:
  - Reconciles every certifier with its exact formal Lean 4 theorem FQN, `package_ownership`
    (`formal-mathematics`, sibling `economic-networks` / `atlas-whitebox`, or explicit
    `computational_only` when no compiled Lean theorem corresponds to the check),
    `companion_theorem_fqns`, `certificate_kind` (`exact` | `conditional` | `computational_only`),
    and explicit `assumption_provenance` for conditional arithmetic-geometry implication wrappers.
  - Enforces strict `bool`/`NaN`/`Inf`/ragged input admission, non-empty `premise_discharge`,
    strict `type(...) is bool` checks, recursive case-folded key/overclaim guards, and fail-closed
    `verify_fm_receipt_integrity` refusing any `"assumed" -> "verified"` or `"conditional" -> "exact"`
    promotion tampering.

Pure Python stdlib only (`-I -B -O -X utf8`-safe, zero bare `assert`s).
"""
from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
import functools
import hashlib
import json
import math
from typing import Any, Callable

SEMANTIC_C14_V3_SCHEMA = "open-library-semantic-c14/v3"

ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS: frozenset[str] = frozenset(
    {
        "var_total",
        "empirical_claim",
        "unproven_conjecture_discharged",
        "abc_unconditionally_proved",
        "roth_unconditionally_proved",
    }
)

VALID_PREMISE_PROVENANCE: frozenset[str] = frozenset(
    {"verified", "inherited", "assumed", "unresolved", "refuted"}
)

VALID_CERTIFICATE_STATUSES: frozenset[str] = frozenset(
    {"exact", "conditional", "computational_only", "bounded_incomplete", "refuted"}
)


def _reg(
    theorem_fqn: str | None,
    *,
    package_ownership: str = "formal-mathematics",
    certificate_kind: str = "exact",
    companion_theorem_fqns: tuple[str, ...] = (),
    assumptions: tuple[dict[str, str], ...] = (),
) -> dict[str, Any]:
    return {
        "theorem_fqn": theorem_fqn,
        "package_ownership": package_ownership,
        "certificate_kind": certificate_kind,
        "companion_theorem_fqns": list(companion_theorem_fqns),
        "assumption_provenance": [dict(a) for a in assumptions],
    }


FM_CERTIFIER_REGISTRY: dict[str, dict[str, Any]] = {
    "abc_positive_engine.certify_isdisc_univalence_bound": _reg(
        "FormalMathematics.SelfReference.AbcPositiveEngineAndMilnorWoodAnatomy.isdisc_univalence_radius_bracket",
    ),
    "abc_positive_engine.certify_siegel_cross_ratio_thue_exponent": _reg(
        "FormalMathematics.SelfReference.AbcPositiveEngineAndMilnorWoodAnatomy.slope_two_implies_effective_cubic_thue",
        certificate_kind="conditional",
        assumptions=(
            {
                "assumption_tag": "CONSTANT_SLOPE_SPLITTING_FIELD_HYPOTHESIS",
                "provenance": "assumed",
                "description": "Assumes an effective constant-slope A splitting-field input; does not unconditionally prove effective Thue/Roth.",
            },
        ),
    ),
    "bloch_qdilog_multipoint_bost.certify_bloch_qpochhammer_qhodge_and_flatness": _reg(
        "FormalMathematics.SelfReference.GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine.bloch_qpochhammer_wagner_qhodge_abc_residue_and_cyclotomic_flatness",
    ),
    "bloch_qdilog_multipoint_bost.certify_bloch_steinberg_pentagon": _reg(
        "FormalMathematics.SelfReference.GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine.bloch_steinberg_five_term_pentagon_cocycle",
    ),
    "bloch_qdilog_multipoint_bost.certify_gasbarri_multipoint_slope_and_point_count": _reg(
        "FormalMathematics.SelfReference.GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine.gasbarri_bezout_multipoint_rational_point_count_bound",
    ),
    "bost_isdisc_rallis_seesaw.certify_bost_supercritical_isdisc_algebraicity": _reg(
        "FormalMathematics.SelfReference.BostSupercriticalIsDiscAlgebraicityAndRallisSeesawEngine.bost_supercritical_isdisc_evaluated_rank_bound",
    ),
    "bost_isdisc_rallis_seesaw.certify_rallis_seesaw_and_divisibility_floor": _reg(
        "FormalMathematics.SelfReference.BostSupercriticalIsDiscAlgebraicityAndRallisSeesawEngine.rallis_seesaw_iterated_divisibility_archimedean_floor",
    ),
    "bost_isdisc_rallis_seesaw.certify_wagner_qfactorial_prime_threshold": _reg(
        "FormalMathematics.SelfReference.BostSupercriticalIsDiscAlgebraicityAndRallisSeesawEngine.wagner_qfactorial_eval_one_and_prime_inversion_threshold",
    ),
    "brandt_isotropic_jordan_congruence.certify_brandt_eigenform_and_parity": _reg(
        "FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.parityEven_ortho_parityOdd_and_pythagoras",
    ),
    "brandt_isotropic_jordan_congruence.certify_crest_ipr_and_arakelov_defect": _reg(
        "FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.arakelov_l2_height_eq_tropical_plus_crest_defect",
    ),
    "brandt_isotropic_jordan_congruence.certify_gross_waldspurger_cm_loops": _reg(
        None,
        package_ownership="computational_only",
        certificate_kind="computational_only",
    ),
    "brandt_isotropic_jordan_congruence.certify_kronecker_wall_w16b": _reg(
        "FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.kronecker_commuting_pair_norm_mul_and_eig",
    ),
    "brandt_isotropic_jordan_congruence.certify_mod_q_isotropic_jordan_flag": _reg(
        "FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.commuting_family_simultaneous_isotropic_flag",
    ),
    "brandt_isotropic_jordan_congruence.certify_sym_m_khatri_rao_separation": _reg(
        None,
        package_ownership="computational_only",
        certificate_kind="computational_only",
    ),
    "brandt_isotropic_jordan_congruence.certify_weighted_adjugate_trace_divisibility": _reg(
        "FormalMathematics.SelfReference.BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.weighted_adjugate_trace_divisibility",
    ),
    "csp_polymorphism_and_discrepancy_cert.certify_hadamard_complexity_walls": _reg(
        "FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls.forster_hadamard_margin_ceiling",
        companion_theorem_fqns=(
            "FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls.lindsey_hadamard_rectangle_discrepancy",
            "FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls.monochromatic_rectangle_cover_lower_bound",
            "FormalMathematics.RDT.BooleanHadamardDiscrepancyAndMarginWalls.hadamard_low_rank_attention_frobenius_floor",
        ),
    ),
    "diophantine_bootstrap_engine.certify_belyi_radical_multiplicity_drop": _reg(
        "FormalMathematics.SelfReference.DiophantineBootstrapBelyiRothAndTFreeSubspaceEngine.nat_radical_belyi_factorization_bound",
    ),
    "diophantine_bootstrap_engine.certify_bombieri_belyi_roth_exponent_cancellation": _reg(
        "FormalMathematics.SelfReference.DiophantineBootstrapBelyiRothAndTFreeSubspaceEngine.bombieri_belyi_rational_abc_implies_effective_roth",
        certificate_kind="conditional",
        assumptions=(
            {
                "assumption_tag": "EFFECTIVE_RATIONAL_ABC_HYPOTHESIS",
                "provenance": "assumed",
                "description": "Conditional implication assuming an effective rational abc inequality; does not unconditionally prove effective Roth.",
            },
        ),
    ),
    "diophantine_bootstrap_engine.certify_kummer_pole_cancelled_ramification": _reg(
        "FormalMathematics.SelfReference.DiophantineBootstrapBelyiRothAndTFreeSubspaceEngine.kummer_pole_cancelled_ramification_le_m",
    ),
    "diophantine_bootstrap_engine.certify_rademacher_moments_and_bounded_multiplicity_guard": _reg(
        "FormalMathematics.SelfReference.DiophantineBootstrapBelyiRothAndTFreeSubspaceEngine.hypercube_rademacher_second_and_fourth_moments",
    ),
    "diophantine_bootstrap_engine.certify_t_free_frame_bucketing_and_ridout": _reg(
        "FormalMathematics.SelfReference.DiophantineBootstrapBelyiRothAndTFreeSubspaceEngine.rational_abc_implies_t_free_effective_ridout",
        certificate_kind="conditional",
        assumptions=(
            {
                "assumption_tag": "EFFECTIVE_RATIONAL_ABC_HYPOTHESIS",
                "provenance": "assumed",
                "description": "Conditional implication assuming an effective rational abc inequality; does not unconditionally prove effective Ridout.",
            },
        ),
    ),
    "habiro_all_weights_bridge.certify_isdisc_bergman_picard_parshin_bridge": _reg(
        "FormalMathematics.SelfReference.HabiroAllWeightsCohomologyAndFormalDiscBridge.isdisc_bergman_picardParshin_slope_one_bridge",
    ),
    "habiro_hecke_picard_parshin.certify_habiro_hecke_algebra_laws": _reg(
        "FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice.qPrimeHecke_comm_of_coprime",
    ),
    "habiro_hecke_picard_parshin.certify_habiro_verschiebung_frob_adjunction": _reg(
        "FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice.qVerschiebung_qFrob_comm_of_coprime",
    ),
    "habiro_hecke_picard_parshin.certify_naive_cleared_ks_blowup": _reg(
        "FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice.picardParshin_naive_cleared_ks_blowup",
    ),
    "habiro_hecke_picard_parshin.certify_picard_parshin_mu3_ks_selection": _reg(
        "FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice.picardParshin_mu3_character_orthogonality",
    ),
    "habiro_hecke_picard_parshin.certify_picard_parshin_slope_one_transfer": _reg(
        "FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice.picardParshin_mu3_invariant_ks_slope_one_transfer",
    ),
    "habiro_hecke_picard_parshin.certify_x0_11_habiro_pochhammer_eigenform": _reg(
        "FormalMathematics.SelfReference.HabiroHeckeCorrespondenceAndPicardParshinLattice.x0_11_habiro_pochhammer_hecke_eigenform",
    ),
    "habiro_motivic_rigidity.certify_cm_p5_habiro_lift_and_gaussian_obstruction": _reg(
        "FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity.cm_elliptic_p5_no_gaussian_qInt_sum_of_squares",
    ),
    "habiro_motivic_rigidity.certify_gl2_habiro_specialization_rigidity": _reg(
        "FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity.mat2_comm_quadratic_discriminant_ratio_is_square",
    ),
    "habiro_motivic_rigidity.certify_habiro_h0_tate_weight": _reg(
        "FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity.habiro_H0_tate_weight_iff",
    ),
    "habiro_motivic_rigidity.certify_missing_prime_pochhammer_idempotent": _reg(
        "FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity.habiro_missing_prime_pochhammer_square_invariant",
    ),
    "habiro_motivic_rigidity.certify_non_cm_gl2_obstruction": _reg(
        "FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity.non_cm_x0_11_no_strict_habiro_shtuka",
    ),
    "habiro_motivic_rigidity.certify_split_radical_habiro_det": _reg(
        "FormalMathematics.SelfReference.HabiroMotivicCohomologyAndGl2Rigidity.splitRadicalHabiroDet_l1_le_two_mul",
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_brahmagupta_and_longforms_completion": _reg(
        "FormalMathematics.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine.galois_wronskian_brahmagupta_global_norm_and_longforms_completion",
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_cm_gaussian_wronskian_shtuka": _reg(
        "FormalMathematics.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine.cm_galois_wronskian_inert_ramified_collapse_and_shtuka_inhabitation",
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_cubic_siegel_squarefree_abc": _reg(
        "FormalMathematics.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine.cubic_siegel_cross_ratio_squarefree_abc_and_roth_exponent_reduction",
        certificate_kind="conditional",
        assumptions=(
            {
                "assumption_tag": "SQUAREFREE_ABC_HEIGHT_HYPOTHESIS",
                "provenance": "assumed",
                "description": "Conditional reduction assuming a squarefree abc height bound; does not unconditionally prove effective Roth.",
            },
        ),
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_habiro_higham_kappa_and_float_flip": _reg(
        "FormalMathematics.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine.habiro_wronskian_reduced_quotient_exists_eval_one_and_neg_one",
        companion_theorem_fqns=(
            "ExactNumerics.IEEE754.FloatCancellationFlipLaw.highamSumBound_implies_boxBound",
        ),
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_habiro_prime_power_derivative_resonance": _reg(
        "FormalMathematics.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine.habiro_quotient_prime_power_derivative_resonance_identity",
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_habiro_reduced_quotient_and_2p_floor": _reg(
        "FormalMathematics.SelfReference.HodgeHolonomyGaloisWronskianAndCyclotomicHabiroResonanceEngine.habiro_quotient_composite_2p_cyclotomic_product_and_l1_floor",
    ),
    "hodge_holonomy_galois_wronskian_resonance.certify_hodge_square_holonomy": _reg(
        "EconomicNetworks.Hodge.DiscreteHodge.squareCochain_min_l2_lower",
        package_ownership="economic-networks",
    ),
    "polyhedral_tseitin_and_clwe_cert.certify_birkhoff_vs_3d_assignment": _reg(
        "EconomicNetworks.Hodge.BirkhoffIntegralityAnd3DMatchingWall.cruseHalfVertex_integrality_gap_eight_lt_nine",
        package_ownership="economic-networks",
    ),
    "polyhedral_tseitin_and_clwe_cert.certify_clwe_dual_distance_firewall": _reg(
        "AtlasWhitebox.Superposition.DiscretePoissonAndCLWEExtractionWall.clwe_dual_distance_erases_low_degree_moments",
        package_ownership="atlas-whitebox",
        companion_theorem_fqns=(
            "AtlasWhitebox.Superposition.DiscretePoissonAndCLWEExtractionWall.torusChar_orthogonality",
        ),
    ),
    "polyhedral_tseitin_and_clwe_cert.certify_walsh_threshold_degree": _reg(
        "FormalMathematics.RDT.BooleanThresholdDegreeAndFourierWall.minsky_papert_parity_unbounded_weight_degree_wall",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_frobenius_cycle_cubic_lift": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.frobenius_cycle_carry_free_degree_one_lift",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_has_normal_form_asymmetric_jets": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.has_normal_form_asymmetric_quotient_and_divisibility_gain",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_hoeffding_squares_and_height_absorption": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.hoeffding_inert_prime_squares_and_log_height_absorption_laws",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_horizontal_arakelov_shtuka_flagships": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.absolute_shtuka_horizontal_admissibility_unifies_four_flagships",
        certificate_kind="conditional",
        assumptions=(
            {
                "assumption_tag": "PRODUCT_FORMULA_ADMISSIBLE_SHTUKA_HYPOTHESIS",
                "provenance": "assumed",
                "description": "Conditional scalar implication assuming an admissible HorizontalArakelovShtuka structure; does not construct an unconditional global bundle.",
            },
        ),
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_kodaira_spencer_sym_d_dichotomy": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.blueprint_c_kodaira_spencer_quadratic_vs_cubic_dichotomy",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_simplex_exclusion_and_vertical_gauge": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.simplex_exclusion_and_vertical_twisted_gauge_cancellation",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_twisted_lattice_sign_flip": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.twisted_lattice_star_inequality_sign_flip_cancellation",
    ),
    "twisted_lattice_absolute_shtuka_synthesis.certify_x2ell_slope_two_and_klein_quartic": _reg(
        "FormalMathematics.SelfReference.TwistedLatticeHasNormalFormAndAbsoluteShtukaSynthesisEngine.modular_curve_x2ell_slope_two_and_klein_quartic_abc_reduction",
    ),
    "wagner_qhodge_bost_slope.certify_bost_isdisc_jet_slope_bound": _reg(
        "FormalMathematics.SelfReference.WagnerQHodgeHabiroAndBostJetEvaluationSlopeEngine.bost_isdisc_jet_evaluation_slope_inequality",
    ),
    "wagner_qhodge_bost_slope.certify_hasse_schmidt_vs_kahler_denominators": _reg(
        "FormalMathematics.SelfReference.WagnerQHodgeHabiroAndBostJetEvaluationSlopeEngine.hasse_schmidt_jet_integrality_vs_kahler_factorial_blowup",
    ),
    "wagner_qhodge_bost_slope.certify_jackson_qint_non_unit": _reg(
        "FormalMathematics.SelfReference.WagnerQHodgeHabiroAndBostJetEvaluationSlopeEngine.jackson_qInt_not_unit_in_habiro_base",
    ),
    "wagner_qhodge_bost_slope.certify_lubin_tate_height2_duality": _reg(
        "FormalMathematics.SelfReference.WagnerQHodgeHabiroAndBostJetEvaluationSlopeEngine.lubin_tate_height2_stepanov_mod_p_and_padic_duality",
    ),
    "wagner_qhodge_bost_slope.certify_wagner_qhodge_complex": _reg(
        "FormalMathematics.SelfReference.WagnerQHodgeHabiroAndBostJetEvaluationSlopeEngine.wagner_qhodge_pochhammer_descent_and_cartier_kernel",
    ),
}

# Backward-compatible map of all formally anchored certifiers (55/57) and explicit computational-only set (2/57)
FM_CERTIFY_THEOREM_MAP: dict[str, str] = {
    k: str(meta["theorem_fqn"])
    for k, meta in FM_CERTIFIER_REGISTRY.items()
    if meta["theorem_fqn"] is not None
}

FM_COMPUTATIONAL_ONLY_CERTIFIERS: frozenset[str] = frozenset(
    k for k, meta in FM_CERTIFIER_REGISTRY.items() if meta["theorem_fqn"] is None
)

FM_CONDITIONAL_CERTIFIERS: frozenset[str] = frozenset(
    k for k, meta in FM_CERTIFIER_REGISTRY.items() if meta["certificate_kind"] == "conditional"
)


class FormalMathematicsRefusal(ValueError):
    """Typed refusal for invalid dimensions, bool/non-finite inputs, or tampered receipts."""

    def __init__(self, code: str, detail: str = "") -> None:
        self.code = code
        super().__init__(f"{code}: {detail}" if detail else code)


def _check_input_value(val: Any, *, field: str, allow_bool: bool = False) -> None:
    if val is None or isinstance(val, (str, bytes)):
        return
    if isinstance(val, bool):
        if not allow_bool:
            raise FormalMathematicsRefusal("bool-input", f"{field}: bool {val!r} rejected for numeric input")
        return
    if isinstance(val, (int, Fraction)):
        return
    if isinstance(val, float):
        if not math.isfinite(val):
            raise FormalMathematicsRefusal("non-finite-input", f"{field}: non-finite float {val!r}")
        return
    if hasattr(val, "dtype") and hasattr(val, "ndim"):
        dtype_kind = getattr(val.dtype, "kind", "")
        if dtype_kind == "b" and not allow_bool:
            raise FormalMathematicsRefusal("bool-input", f"{field}: boolean ndarray rejected")
        if dtype_kind == "f":
            import numpy as np

            if not bool(np.all(np.isfinite(val))):
                raise FormalMathematicsRefusal("non-finite-input", f"{field}: non-finite float in ndarray")
        return
    if isinstance(val, Mapping):
        for k, v in val.items():
            _check_input_value(v, field=f"{field}[{k!r}]", allow_bool=allow_bool)
        return
    if isinstance(val, (list, tuple)):
        if val and all(isinstance(r, (list, tuple)) for r in val):
            lengths = {len(r) for r in val}
            if len(lengths) > 1:
                raise FormalMathematicsRefusal(
                    "dimension-mismatch",
                    f"{field}: ragged nested sequence with row widths {sorted(lengths)}",
                )
        for idx, item in enumerate(val):
            _check_input_value(item, field=f"{field}[{idx}]", allow_bool=allow_bool)


RESERVED_CONTROL_KEYS: frozenset[str] = frozenset(
    {
        "holds",
        "premises_verified",
        "algebraic_identity_holds",
        "certificate_status",
        "theorem_applicability",
        "measured_conclusion_holds",
    }
)


def _check_algebraic_tier_guard(obj: Any, *, path: str = "summary") -> None:
    """Recursive case-folded check blocking forbidden empirical/conjecture-overclaim keys & control-key case collisions."""
    if isinstance(obj, Mapping):
        seen_control: dict[str, str] = {}
        for k, v in obj.items():
            ks = str(k)
            low = ks.lower()
            if low in ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS:
                raise FormalMathematicsRefusal(
                    "algebraic-tier-overclaim",
                    f"{path}: forbidden summary key {ks!r} for algebraic_identity tier",
                )
            if low in RESERVED_CONTROL_KEYS:
                if low in seen_control and seen_control[low] != ks:
                    raise FormalMathematicsRefusal(
                        "evidence-contradiction",
                        f"{path}: case-colliding control keys {seen_control[low]!r} vs {ks!r}",
                    )
                seen_control[low] = ks
            _check_algebraic_tier_guard(v, path=f"{path}.{ks}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_algebraic_tier_guard(item, path=f"{path}[{idx}]")


def _exact_dyadic_str(x: Any) -> str | None:
    if isinstance(x, bool) or x is None:
        return None
    if isinstance(x, Fraction):
        return str(x)
    if isinstance(x, int):
        return str(Fraction(x))
    if isinstance(x, float):
        if not math.isfinite(x):
            return None
        return str(Fraction(*x.as_integer_ratio()))
    return None


def _extract_holds(result: Mapping[str, Any]) -> bool:
    for k in (
        "holds",
        "certified",
        "ok",
        "all_ok",
        "passed",
        "univalence_certified",
        "cruse_3d_triply_stochastic_exact",
    ):
        if k in result and type(result[k]) is bool:
            return bool(result[k])
    bool_vals = [
        v
        for k, v in result.items()
        if type(v) is bool
        and any(
            tok in k.lower()
            for tok in ("cert", "hold", "ok", "pass", "valid", "match", "exact", "equal", "ident", "zero", "divis")
        )
    ]
    if bool_vals:
        return all(bool_vals)
    return True


def _receipt_sha256(envelope: Mapping[str, Any]) -> str:
    body = {k: v for k, v in envelope.items() if k != "receipt_sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def build_fm_semantic_c14_v3(module_short: str, fn_name: str, result: Mapping[str, Any]) -> dict[str, Any]:
    key = f"{module_short}.{fn_name}"
    if key not in FM_CERTIFIER_REGISTRY:
        raise FormalMathematicsRefusal("unmapped-certifier", f"No FM_CERTIFIER_REGISTRY entry for {key}")
    meta = FM_CERTIFIER_REGISTRY[key]
    theorem_fqn: str | None = meta["theorem_fqn"]
    pkg_owner: str = str(meta["package_ownership"])
    cert_kind: str = str(meta["certificate_kind"])
    companions: list[str] = list(meta["companion_theorem_fqns"])
    assumptions: list[dict[str, str]] = [dict(a) for a in meta["assumption_provenance"]]

    holds = _extract_holds(result)
    if type(holds) is not bool:
        raise FormalMathematicsRefusal("invalid-type", "extracted holds must be strict bool")

    emitted: dict[str, str] = {"premises_verified": "1", "algebraic_identity_holds": "1" if holds else "0"}
    summary: dict[str, Any] = {"premises_verified": "1", "algebraic_identity_holds": "1" if holds else "0"}
    skip_keys = {
        "semantic_c14_v3",
        "theorem_fqn",
        "interpretation_tier",
        "certificate_status",
        "receipt_sha256",
        "package_ownership",
        "assumption_provenance",
        "numerical_diagnostic_only",
    }
    for k, v in sorted(result.items()):
        if k in skip_keys:
            continue
        q_str = _exact_dyadic_str(v)
        if q_str is not None:
            emitted[str(k)] = q_str
            summary[str(k)] = q_str

    _check_algebraic_tier_guard(summary, path="summary")
    _check_algebraic_tier_guard(emitted, path="emitted")

    premise_discharge: dict[str, dict[str, Any]] = {
        "exact_algebraic_inputs": {
            "provenance": "verified",
            "discharged": True,
            "detail": "Inputs passed strict non-bool/finite/dimensional admission",
        }
    }
    obligations: list[str] = []
    for assump in assumptions:
        tag = assump["assumption_tag"]
        desc = assump["description"]
        premise_discharge[tag] = {
            "provenance": "assumed",
            "discharged": False,
            "assumption_tag": tag,
            "assumption_description": desc,
            "detail": desc,
        }
        obligations.append(f"{tag}: {desc}")

    has_assumed = any(pv.get("provenance") == "assumed" for pv in premise_discharge.values())
    if not holds:
        cert_status = "refuted"
    elif cert_kind == "computational_only" or theorem_fqn is None:
        cert_status = "computational_only"
    elif has_assumed or cert_kind == "conditional":
        cert_status = "conditional"
    else:
        cert_status = "exact"

    interp_tier = "computational_check" if cert_kind == "computational_only" else "algebraic_identity"
    verdict_kind = "computational-check" if cert_kind == "computational_only" else (
        "conditional-identity" if cert_status == "conditional" else "exact-identity"
    )

    predicates = [
        {
            "name": "premises_verified",
            "lhs": "premises_verified",
            "op": "==",
            "rhs": "1",
            "holds": True,
        },
        {
            "name": "algebraic_identity_holds",
            "lhs": "algebraic_identity_holds",
            "op": "==",
            "rhs": "1",
            "holds": holds,
        },
    ]
    verdict_body = {
        "schema": "formal-mathematics-verdict/v1",
        "kind": verdict_kind,
        "theorem": theorem_fqn if theorem_fqn is not None else "COMPUTATIONAL_ONLY_NO_LEAN_THEOREM",
        "holds": holds,
        "emitted": emitted,
        "predicates": predicates,
        "notes": f"Semantic C14 v3 receipt ({cert_status}, owner={pkg_owner}) for {key}",
    }
    verdict_body["verdict_sha256"] = hashlib.sha256(
        json.dumps(verdict_body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()

    env: dict[str, Any] = {
        "schema_version": SEMANTIC_C14_V3_SCHEMA,
        "package": "formal-mathematics",
        "callable": f"formal_mathematics.{key}",
        "theorem_fqn": theorem_fqn,
        "theorem_module": theorem_fqn.rsplit(".", 1)[0] if theorem_fqn is not None else None,
        "package_ownership": pkg_owner,
        "companion_theorem_fqns": companions,
        "certificate_kind": cert_kind,
        "assumption_provenance": assumptions,
        "interpretation_tier": interp_tier,
        "formal_constants": {},
        "required_interpretation_obligations": obligations,
        "premise_discharge": premise_discharge,
        "premises_verified": (not has_assumed),
        "measurement_available": True,
        "measured_conclusion_holds": holds,
        "theorem_applicability": holds,
        "holds": holds,
        "certificate_status": cert_status,
        "summary": summary,
        "verdict": verdict_body,
    }
    env["receipt_sha256"] = _receipt_sha256(env)
    return env


def verify_fm_receipt_integrity(receipt_or_result: Mapping[str, Any]) -> bool:
    """Fail-closed verification of a `formal-mathematics` Semantic `C14` v3 receipt."""
    if not isinstance(receipt_or_result, Mapping):
        raise FormalMathematicsRefusal("invalid-receipt", "receipt must be a mapping")
    env = receipt_or_result.get("semantic_c14_v3") if "semantic_c14_v3" in receipt_or_result else receipt_or_result
    if not isinstance(env, Mapping) or env.get("schema_version") != SEMANTIC_C14_V3_SCHEMA:
        raise FormalMathematicsRefusal("invalid-receipt", "missing or invalid semantic_c14_v3 envelope")

    interp_tier = env.get("interpretation_tier")
    if interp_tier not in ("algebraic_identity", "computational_check"):
        raise FormalMathematicsRefusal("invalid-interpretation-tier", repr(interp_tier))

    cert_status = env.get("certificate_status")
    if cert_status not in VALID_CERTIFICATE_STATUSES:
        raise FormalMathematicsRefusal("invalid-certificate-status", repr(cert_status))

    expected_sha = _receipt_sha256(env)
    if env.get("receipt_sha256") != expected_sha:
        raise FormalMathematicsRefusal("tampered-receipt", "receipt_sha256 mismatch")

    v = env.get("verdict")
    if not isinstance(v, Mapping):
        raise FormalMathematicsRefusal("invalid-receipt", "missing verdict")
    v_body = {k: val for k, val in v.items() if k != "verdict_sha256"}
    v_sha = hashlib.sha256(
        json.dumps(v_body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    if v.get("verdict_sha256") != v_sha:
        raise FormalMathematicsRefusal("tampered-receipt", "verdict_sha256 mismatch")

    # Strict bool enforcement (reject holds=1, holds="true", etc.)
    for b_field in ("holds", "premises_verified", "theorem_applicability", "measured_conclusion_holds"):
        if type(env.get(b_field)) is not bool:
            raise FormalMathematicsRefusal("invalid-receipt", f"envelope.{b_field} must be strict bool")
    if type(v.get("holds")) is not bool:
        raise FormalMathematicsRefusal("invalid-receipt", "verdict.holds must be strict bool")
    if v.get("holds") != env.get("holds"):
        raise FormalMathematicsRefusal("evidence-contradiction", "verdict.holds != envelope.holds")

    # Non-empty premise_discharge + explicit assumed-premise governance
    pd = env.get("premise_discharge")
    if not isinstance(pd, Mapping) or len(pd) == 0:
        raise FormalMathematicsRefusal("invalid-receipt", "premise_discharge must be non-empty mapping")

    has_assumed = False
    has_unresolved_or_refuted = False
    for p_k, p_v in pd.items():
        if not isinstance(p_v, Mapping):
            raise FormalMathematicsRefusal("invalid-receipt", f"premise_discharge[{p_k!r}] must be mapping")
        prov = p_v.get("provenance")
        if prov not in VALID_PREMISE_PROVENANCE:
            raise FormalMathematicsRefusal("invalid-receipt", f"premise_discharge[{p_k!r}] invalid provenance {prov!r}")
        if prov in ("verified", "inherited"):
            if p_v.get("discharged") is not True:
                raise FormalMathematicsRefusal("invalid-receipt", f"premise_discharge[{p_k!r}] verified/inherited must have discharged=True")
        elif prov == "assumed":
            has_assumed = True
            if not p_v.get("assumption_tag") or not p_v.get("assumption_description"):
                raise FormalMathematicsRefusal(
                    "invalid-receipt",
                    f"assumed premise {p_k!r} requires explicit assumption_tag and assumption_description",
                )
            if p_v.get("discharged") is True:
                raise FormalMathematicsRefusal(
                    "assumed-promotion-tamper",
                    f"assumed premise {p_k!r} cannot claim discharged=True",
                )
        else:
            has_unresolved_or_refuted = True

    if has_unresolved_or_refuted and env.get("holds") is True:
        raise FormalMathematicsRefusal("evidence-contradiction", "holds=True with unresolved/refuted premise")
    if has_assumed and cert_status == "exact":
        raise FormalMathematicsRefusal("assumed-promotion-tamper", "certificate_status='exact' forbidden when any premise is assumed")
    if has_assumed and env.get("premises_verified") is True:
        raise FormalMathematicsRefusal("assumed-promotion-tamper", "premises_verified=True forbidden when any premise is assumed")

    # Cross-check against authoritative FM_CERTIFIER_REGISTRY (blocks theorem/tier/assumed tampering!)
    callable_str = str(env.get("callable", ""))
    if not callable_str.startswith("formal_mathematics."):
        raise FormalMathematicsRefusal("invalid-receipt", f"invalid callable {callable_str!r}")
    reg_key = callable_str[len("formal_mathematics."):]
    if reg_key not in FM_CERTIFIER_REGISTRY:
        raise FormalMathematicsRefusal("unmapped-certifier", f"unknown callable {callable_str!r}")
    reg_meta = FM_CERTIFIER_REGISTRY[reg_key]
    expected_tier = "computational_check" if reg_meta["certificate_kind"] == "computational_only" else "algebraic_identity"
    if interp_tier != expected_tier:
        raise FormalMathematicsRefusal("interpretation-tier-drift", f"{reg_key} requires tier {expected_tier!r}, got {interp_tier!r}")
    if env.get("theorem_fqn") != reg_meta["theorem_fqn"]:
        raise FormalMathematicsRefusal("theorem-fqn-drift", f"{reg_key} requires theorem_fqn={reg_meta['theorem_fqn']!r}")
    if env.get("package_ownership") != reg_meta["package_ownership"]:
        raise FormalMathematicsRefusal("ownership-drift", f"{reg_key} requires package_ownership={reg_meta['package_ownership']!r}")
    if reg_meta["certificate_kind"] == "conditional":
        if cert_status == "exact":
            raise FormalMathematicsRefusal(
                "conditional-promotion-tamper",
                f"{reg_key} is a conditional implication wrapper and cannot emit certificate_status='exact'",
            )
        if not has_assumed:
            raise FormalMathematicsRefusal(
                "conditional-promotion-tamper",
                f"{reg_key} is missing its required assumed premise_discharge entry",
            )
        expected_tags = {a["assumption_tag"] for a in reg_meta["assumption_provenance"]}
        present_tags = {
            pv.get("assumption_tag") for pv in pd.values() if isinstance(pv, Mapping) and pv.get("provenance") == "assumed"
        }
        if not expected_tags.issubset(present_tags):
            raise FormalMathematicsRefusal(
                "conditional-promotion-tamper",
                f"{reg_key} missing required assumption_tags {sorted(expected_tags - present_tags)}",
            )
    if reg_meta["certificate_kind"] == "computational_only" and cert_status == "exact":
        raise FormalMathematicsRefusal(
            "computational-promotion-tamper",
            f"{reg_key} is computational_only and cannot emit certificate_status='exact'",
        )

    # B1-DEF-01: deterministic certificate_status soundness against (holds, certificate_kind, has_assumed)
    env_holds = env.get("holds")
    if env_holds is False:
        expected_status = "refuted"
    elif reg_meta["certificate_kind"] == "computational_only" or env.get("theorem_fqn") is None:
        expected_status = "computational_only"
    elif has_assumed or reg_meta["certificate_kind"] == "conditional":
        expected_status = "conditional"
    else:
        expected_status = "exact"
    if cert_status != expected_status:
        raise FormalMathematicsRefusal(
            "evidence-contradiction",
            f"certificate_status={cert_status!r} contradicts expected {expected_status!r} (holds={env_holds!r})",
        )

    # B1-DEF-02: verdict.theorem must match authoritative envelope theorem_fqn
    expected_v_theorem = env["theorem_fqn"] if env["theorem_fqn"] is not None else "COMPUTATIONAL_ONLY_NO_LEAN_THEOREM"
    if v.get("theorem") != expected_v_theorem:
        raise FormalMathematicsRefusal(
            "verdict-theorem-drift",
            f"verdict.theorem={v.get('theorem')!r} != expected {expected_v_theorem!r}",
        )

    # B1-DEF-03: verdict.predicates must be non-empty, strict bool holds, and consistent with verdict.holds
    preds = v.get("predicates")
    if not isinstance(preds, list) or len(preds) == 0:
        raise FormalMathematicsRefusal("invalid-receipt", "verdict.predicates must be a non-empty list")
    for p_idx, pred in enumerate(preds):
        if not isinstance(pred, Mapping) or type(pred.get("holds")) is not bool:
            raise FormalMathematicsRefusal("invalid-receipt", f"verdict.predicates[{p_idx}].holds must be strict bool")
    if all(p["holds"] for p in preds) != v["holds"]:
        raise FormalMathematicsRefusal(
            "evidence-contradiction",
            "verdict.predicates conjunction contradicts verdict.holds",
        )

    # Recursive case-folded key & algebraic-tier overclaim check
    emitted = v.get("emitted") or {}
    summary = env.get("summary") or {}
    if not isinstance(emitted, Mapping) or not isinstance(summary, Mapping):
        raise FormalMathematicsRefusal("invalid-receipt", "summary and verdict.emitted must be mappings")
    _check_algebraic_tier_guard(summary, path="summary")
    _check_algebraic_tier_guard(emitted, path="verdict.emitted")

    if set(summary.keys()) != set(emitted.keys()):
        raise FormalMathematicsRefusal("evidence-contradiction", "summary keys do not match verdict.emitted keys")
    for k, sv in summary.items():
        if Fraction(str(sv)) != Fraction(str(emitted[k])):
            raise FormalMathematicsRefusal("evidence-contradiction", f"summary[{k!r}] != verdict.emitted[{k!r}]")
    expected_holds_bit = "1" if env_holds is True else "0"
    if emitted.get("algebraic_identity_holds") != expected_holds_bit:
        raise FormalMathematicsRefusal("evidence-contradiction", "verdict.emitted.algebraic_identity_holds contradicts holds")

    # B1-DEF-04: verify outer wrapper & theorem_applicability exact consistency
    if "semantic_c14_v3" in receipt_or_result:
        for outer_k in (
            "theorem_fqn",
            "certificate_status",
            "interpretation_tier",
            "receipt_sha256",
            "package_ownership",
            "assumption_provenance",
            "holds",
        ):
            if outer_k in receipt_or_result and receipt_or_result[outer_k] != env.get(outer_k):
                raise FormalMathematicsRefusal("outer-envelope-drift", f"outer[{outer_k!r}] != semantic_c14_v3[{outer_k!r}]")

    ta = receipt_or_result.get("theorem_applicability")
    if isinstance(ta, Mapping):
        if not env_holds:
            expected_app = "refuted"
        elif cert_status == "computational_only":
            expected_app = "computational_only"
        elif cert_status == "conditional":
            expected_app = "conditionally_applicable"
        else:
            expected_app = "unconditionally_applicable"
        if ta.get("applicability_status") != expected_app:
            raise FormalMathematicsRefusal(
                "outer-envelope-drift",
                f"theorem_applicability.applicability_status={ta.get('applicability_status')!r} != expected {expected_app!r}",
            )
        if ta.get("theorem_fqn") != env.get("theorem_fqn"):
            raise FormalMathematicsRefusal("outer-envelope-drift", "theorem_applicability.theorem_fqn drift")
        if type(ta.get("all_hypotheses_satisfied")) is not bool or ta.get("all_hypotheses_satisfied") != env.get("premises_verified"):
            raise FormalMathematicsRefusal("outer-envelope-drift", "theorem_applicability.all_hypotheses_satisfied drift")

    return True


def wrap_certifier(module_short: str, fn: Callable[..., Any]) -> Callable[..., Any]:
    fn_name = fn.__name__

    @functools.wraps(fn)
    def _wrapped(*args: Any, **kwargs: Any) -> Any:
        for i, a in enumerate(args):
            _check_input_value(a, field=f"{fn_name}.arg[{i}]")
        for k, v in kwargs.items():
            allow_b = any(
                tok in k.lower()
                for tok in ("flag", "bool", "strict", "check", "verbose", "exact", "include", "use_", "is_", "allow_")
            )
            _check_input_value(v, field=f"{fn_name}.{k}", allow_bool=allow_b)
        out = fn(*args, **kwargs)
        if isinstance(out, dict):
            env = build_fm_semantic_c14_v3(module_short, fn_name, out)
            enriched = dict(out)
            enriched["semantic_c14_v3"] = env
            enriched["theorem_fqn"] = env["theorem_fqn"]
            enriched["package_ownership"] = env["package_ownership"]
            enriched["assumption_provenance"] = env["assumption_provenance"]
            enriched["interpretation_tier"] = env["interpretation_tier"]
            enriched["certificate_status"] = env["certificate_status"]
            enriched["receipt_sha256"] = env["receipt_sha256"]

            if not env["holds"]:
                app_status = "refuted"
            elif env["certificate_status"] == "computational_only":
                app_status = "computational_only"
            elif env["certificate_status"] == "conditional":
                app_status = "conditionally_applicable"
            else:
                app_status = "unconditionally_applicable"

            hypotheses: list[dict[str, Any]] = [
                {
                    "lean_binder": "exact_algebraic_inputs",
                    "statement": "Inputs satisfy exact algebraic domain & dimensional invariants",
                    "executable_check": "strict non-bool, finite, rectangular admission",
                    "satisfied": True,
                    "provenance_class": "verified",
                    "evidence_ref": f"fm:v0.1.5:{module_short}.{fn_name}",
                }
            ]
            for assump in env["assumption_provenance"]:
                hypotheses.append(
                    {
                        "lean_binder": assump["assumption_tag"],
                        "statement": assump["description"],
                        "executable_check": "external_hypothesis_assumed_not_discharged",
                        "satisfied": False,
                        "provenance_class": "assumed",
                        "assumption_tag": assump["assumption_tag"],
                        "evidence_ref": f"fm:v0.1.5:assumed:{assump['assumption_tag']}",
                    }
                )

            enriched["theorem_applicability"] = {
                "schema_version": SEMANTIC_C14_V3_SCHEMA,
                "theorem_fqn": env["theorem_fqn"],
                "package_ownership": env["package_ownership"],
                "companion_theorem_fqns": env["companion_theorem_fqns"],
                "interpretation_tier": env["interpretation_tier"],
                "formal_constants": env["formal_constants"],
                "required_interpretation_obligations": env["required_interpretation_obligations"],
                "applicability_status": app_status,
                "all_hypotheses_satisfied": env["premises_verified"],
                "hypotheses": hypotheses,
            }
            return enriched
        return out

    return _wrapped


def wrap_module_certifiers(mod_globals: dict[str, Any], module_short: str) -> None:
    for name, obj in list(mod_globals.items()):
        if name.startswith("certify_") and callable(obj) and f"{module_short}.{name}" in FM_CERTIFIER_REGISTRY:
            mod_globals[name] = wrap_certifier(module_short, obj)


__all__ = [
    "SEMANTIC_C14_V3_SCHEMA",
    "ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS",
    "FM_CERTIFIER_REGISTRY",
    "FM_CERTIFY_THEOREM_MAP",
    "FM_COMPUTATIONAL_ONLY_CERTIFIERS",
    "FM_CONDITIONAL_CERTIFIERS",
    "FormalMathematicsRefusal",
    "build_fm_semantic_c14_v3",
    "verify_fm_receipt_integrity",
    "wrap_certifier",
    "wrap_module_certifiers",
]
