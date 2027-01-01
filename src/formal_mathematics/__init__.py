"""`formal-mathematics` (`v0.1.5`) — Standalone Pure-Mathematics Verification Engines.

Zero `torch`, zero `sympy`, zero `scipy`; Python stdlib + `numpy>=1.24` only.
"""
from __future__ import annotations

from . import certificates
from .certificates import (
    FM_CERTIFIER_REGISTRY,
    FM_CERTIFY_THEOREM_MAP,
    FM_COMPUTATIONAL_ONLY_CERTIFIERS,
    FM_CONDITIONAL_CERTIFIERS,
    FormalMathematicsRefusal,
    verify_fm_receipt_integrity,
)
from . import abc_positive_engine
from . import bloch_qdilog_multipoint_bost
from . import bost_isdisc_rallis_seesaw
from . import brandt_isotropic_jordan_congruence
from . import csp_polymorphism_and_discrepancy_cert
from . import diophantine_bootstrap_engine
from . import habiro_all_weights_bridge
from . import habiro_hecke_picard_parshin
from . import habiro_motivic_rigidity
from . import hodge_holonomy_galois_wronskian_resonance
from . import polyhedral_tseitin_and_clwe_cert
from . import twisted_lattice_absolute_shtuka_synthesis
from . import two_error_tensor_auditor
from . import wagner_qhodge_bost_slope

__version__ = "0.1.6"

__all__ = [
    "__version__",
    "certificates",
    "FM_CERTIFIER_REGISTRY",
    "FM_CERTIFY_THEOREM_MAP",
    "FM_COMPUTATIONAL_ONLY_CERTIFIERS",
    "FM_CONDITIONAL_CERTIFIERS",
    "FormalMathematicsRefusal",
    "verify_fm_receipt_integrity",
    "abc_positive_engine",
    "bloch_qdilog_multipoint_bost",
    "bost_isdisc_rallis_seesaw",
    "brandt_isotropic_jordan_congruence",
    "csp_polymorphism_and_discrepancy_cert",
    "diophantine_bootstrap_engine",
    "habiro_all_weights_bridge",
    "habiro_hecke_picard_parshin",
    "habiro_motivic_rigidity",
    "hodge_holonomy_galois_wronskian_resonance",
    "polyhedral_tseitin_and_clwe_cert",
    "twisted_lattice_absolute_shtuka_synthesis",
    "two_error_tensor_auditor",
    "wagner_qhodge_bost_slope",
]
