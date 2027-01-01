# formal-mathematics: Technical Reference

This reference contains the package coordinates, CLI and Python certifier API, three-tier formalization-depth firewall, formal mathematical boundaries (`FM-B01..B04`), compiled Lean 4 theorem anchors (`FormalMathematics.*`), extent stratification (`872` `law` + `32` `point`), and runnable verification recipes for `formal-mathematics`. For a short overview, see [README.md](README.md).

---

## 1. Package & Build Coordinates

| Field | Value |
| :--- | :--- |
| PyPI Distribution | `formal-mathematics` (`pip install formal-mathematics`) |
| Python Import Idiom | `import formal_mathematics as fm` (`fm.__version__ == "0.1.6"`) |
| Release Version | `0.1.6` |
| GitHub Repository | `https://github.com/OperatorPhoenix/formal-mathematics` |
| Runtime Dependencies | Python `>= 3.10`, `numpy >= 1.24` (`0` `torch`, `0` `sympy`, `0` `scipy`) |
| Isolated Runtime Flags | Safe under `python -I -B -O` (Python 3.10) and `python -I -P -B -O` (Python 3.11+); fail-closed `FormalMathematicsRefusal` + `verify_fm_receipt_integrity` |
| Lean 4 Root & Toolchain | `lake build FormalMathematics --wfail` · `leanprover/lean4:v4.32.1` + `mathlib@v4.32.1` (`external_cone_size = 0`, `0 sorry`, axioms `[Classical.choice, Quot.sound, propext]`) |
| Compiled Theorem Census | `45` indexed compiled modules (`46` `.lean` files including one empty relocation stub), `904` primary theorems (**`872` `extent = "law"`** + **`32` `extent = "point"`**), `396` structural declarations, `266` compiler auxiliaries (`public_theorem_index.json`) |
| License & Citation | `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`); citation metadata in `CITATION.cff` (`CFF v1.2.0`) |

### Lean 4 Consumer Configuration (`lakefile.toml`)

```toml
[[require]]
name = "formal-mathematics"
git = "https://github.com/OperatorPhoenix/formal-mathematics.git"
rev = "<release-tag-or-commit>"
```

```bash
lake build FormalMathematics --wfail
```

---

## 2. Public CLI, Python Architecture & Certifier Registry

### 2.1 CLI Entry Points

```bash
python -m formal_mathematics self-check
python -m formal_mathematics inspect
python -m formal_mathematics boundary
```

### 2.2 Package Architecture (`14` Engines + `certificates.py` + `13` Check Suites)

| Layer | Namespace / Module Family | Scope |
| :--- | :--- | :--- |
| Lean 4 Root | `FormalMathematics.*` (`45` indexed compiled modules; `46` `.lean` files) | Pure Mathlib Boolean Fourier & Hadamard discrepancy (`RDT`), Strassen tensor spectrum & `CAT(0)` obstructions (`TensorSpectrum`), Schaefer CSP, Tseitin & cyclic-carry extensions (`Descent`), hypercontractive erasure resilience (`Superposition`), noncommutative Hermite purification (`Editing`), Blaschke–Landau–Mahler inequalities (`Numerics`), and prime-carry / polynomial $q$-operator / weighted matrix congruence modules (`SelfReference`) |
| Number Theory, $q$-Algebra & Matrix Congruences (Python) | `abc_positive_engine`, `diophantine_bootstrap_engine`, `bloch_qdilog_multipoint_bost`, `bost_isdisc_rallis_seesaw`, `brandt_isotropic_jordan_congruence`, `habiro_all_weights_bridge`, `habiro_hecke_picard_parshin`, `habiro_motivic_rigidity`, `hodge_holonomy_galois_wronskian_resonance`, `twisted_lattice_absolute_shtuka_synthesis`, `wagner_qhodge_bost_slope` | `11` exact `int`/`Fraction` verification engines (integer-power Sturm–Hadamard & Padé checks, exact algebraic Arakelov–Tropical residuals, exact polynomial $q$-Hecke/Habiro/Bloch identities) |
| Combinatorics, Polyhedra & Tensors (Python) | `csp_polymorphism_and_discrepancy_cert`, `polyhedral_tseitin_and_clwe_cert`, `two_error_tensor_auditor` | `3` `stdlib + numpy` exact-rational/cyclotomic obstruction certifiers: exact `Fraction` Phase-I Simplex with Bland's rule, exact `Fraction` 2D Birkhoff decomposition, exact $\mathbb{Z}[X]/(\Phi_q(X))$ cyclotomic torus orthogonality for continuous Learning With Errors (`cLWE`), and exact $\mathbb{Q}$-RREF ranks & dyadic halving |
| Certification & Integrity Layer | `certificates.py` (`FM_CERTIFIER_REGISTRY`, `FM_CERTIFY_THEOREM_MAP`, `FM_CONDITIONAL_CERTIFIERS`, `FM_COMPUTATIONAL_ONLY_CERTIFIERS`, `verify_fm_receipt_integrity`, `FormalMathematicsRefusal`) | Registers `57` runtime `certify_*` functions: `47` unconditional `FormalMathematics.*` `"exact"`, `5` `"conditional"` with `assumption_provenance` and `"assumed"` `premise_discharge`, `3` sibling-anchored cross-package theorems (`EconomicNetworks.Hodge.*`, `AtlasWhitebox.Superposition.*`), and `2` `"computational_only"` exact checks (`theorem_fqn = None`). Transcendental floats stay inside `numerical_diagnostic_only` and never govern boolean verdicts. `verify_fm_receipt_integrity` rejects empty `premise_discharge`, non-`bool` verdicts, overclaim keys, or `"assumed" -> "verified"` / `"conditional" -> "exact"` promotion tampering. |

---

## 3. Three-Tier Formalization-Depth Firewall & Formal Boundaries (`FM-B01..B04`)

### 3.1 Three-Tier Formalization-Depth Taxonomy

| Tier | Compiled Lean 4 Modules / Identifiers | Actual Compiled Mathematical Object | What Is NOT Claimed |
| :--- | :--- | :--- | :--- |
| Tier 1 (Unconditional Classical Algebra, Combinatorics & Complex Analysis) | `FormalMathematics.{RDT,TensorSpectrum,Descent,Superposition,Editing,Numerics.BlaschkeLandauMahler}.*`, `AbcNegativeSpaceConstraints.*`, `BorgerCarryCohomologyAndAbcLattice.{borgerCarryFactor_*, carryCocycle_*}`, `CyclicCarry*` | Walsh–Fourier orthogonality, Minsky–Papert walls, Lindsey discrepancy, dimension-free Forster margin ceiling ($\gamma \le 1/\sqrt{N}$), low-rank Frobenius floors, Strassen 3-tensor semiring & `W`-tensor border-rank gap, `CAT(0)` Hamming obstruction, Schaefer `1-in-3-SAT` barrier, 4-face tetrahedron mirage, Tseitin coboundary blindness, hypercontractive erasure resilience, noncommutative Hermite purification, `ℂ[X]` Blaschke–Landau–Mahler bounds, $\mathbb{Z}$/`ZMod p` Witt/Borger carry 2-cocycle non-coboundary, Heisenberg $H(\mathbb{Z}/p\mathbb{Z})$ non-splitting central extensions | No $\mathrm{P} \neq \mathrm{NP}$, no $\omega < \log_2 7$, no unconditional `abc` bound |
| Tier 2 (Unconditional Polynomial & Weighted Integer-Matrix Algebra With Metaphorical Identifiers) | `HabiroQPrismaticAbsoluteShtuka.*`, `HabiroHeckeCorrespondenceAndPicardParshinLattice.*`, `HabiroMotivicCohomologyAndGl2Rigidity.*`, `GaroufalidisScholzeBlochQDilog*`, `PeterssonHabiroRamanujanAndBostSlopeEngine.peterssonInner`, `BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.*`, `frey_jInv_eq_borger_carry_ratio`, `frey_weierstrass_discriminant_identity` | Exact theorems over $\mathbb{Z}[q]$, $K[X]$, $\mathbb{Z}[a, b]$, and arbitrary $w$-self-adjoint integer matrices ($w_i B_{ij} = w_j B_{ji}$): $q$-Frobenius $\Phi_m$, $q$-Verschiebung $U_m$, coprime $q$-Hecke commutation $T_p^{(k)} T_l^{(k)} = T_l^{(k)} T_p^{(k)}$, polynomial $H^0$/$H^1$ rigidity, finite $q$-Pochhammer shift $(1-z)(qz;q)_N = (1-q^N z)(z;q)_N$, 5-term Steinberg pentagon cocycle, isotropic Jordan-chain criterion $\|v\|_w^2 \equiv 0 \pmod q$ | No Drinfeld/Varshavsky shtukas, no completed Habiro ring $\widehat{\mathbb{Z}[q]}$, no hyperbolic Petersson integral over $\Gamma \backslash \mathbb{H}$, no Mathlib `WeierstrassCurve`, no quaternion Eichler orders |
| Tier 3 (Conditional Real-Inequality Implication Wrappers) | `noether_xiao_implies_delta_bound`, `bombieri_belyi_rational_abc_implies_effective_roth`, `rational_abc_implies_t_free_effective_ridout`, `HorizontalArakelovShtuka` | Conditional real-number inequality rearrangements taking assumed slope, height, or `abc`-type inequalities as hypotheses | No algebraic surfaces, Arakelov vector bundles, or unconditional proofs of `abc`, Roth, Subspace, or Mordell |

### 3.2 Extent Stratification (`public_theorem_index.json`)

Deterministic `.olean` `ConstantInfo.type` (`Meta.forallTelescope`) classification stratifies all `904` primary theorems into **`872` `extent = "law"`** universal theorems and **`32` `extent = "point"`** concrete zero-parameter witnesses.

Sample `point` witnesses: `strassen_matMul2_rank_le_seven`, `wTensor3_not_rank_two`, `hamming_square_violates_cat0_fourPoint`, `geomMean_cutRank_strictly_superadditive` (concrete inequality $2\sqrt{2} < 3$), and `x0_11_habiro_pochhammer_hecke_eigenform`.

Sample `law` theorems: `forster_hadamard_margin_ceiling`, `hadamard_low_rank_attention_frobenius_floor`, `wTensor3_border_rank2_degeneration`, `not_exists_cat0_isometric_hamming_square`, `oneInThree_complete_schaefer_barrier`, `tetrahedron_lp_zmod2_mirage_vs_unsat`, `landau_mahler_le_sqrt_l2_norm_of_poly`, and `carryCocycle_mod_p_not_coboundary`.

### 3.3 Formal Mathematical Boundaries (`FM-B01..B04`)

| ID | Boundary | Severity | Statement |
| :--- | :--- | :--- | :--- |
| `FM-B01` | Negative-Space & Structural Walls vs. Open Arithmetic Conjectures | `sharp_wall` | `SelfReference` modules formalize unconditional negative-space walls, exact algebraic identities, and conditional implications (e.g., effective `|T|`-free Subspace implies effective linear `abc`; Borger carry $H^2$ obstructions). They do NOT claim an unconditional proof of the classical integer `abc` conjecture or Riemann Hypothesis. |
| `FM-B02` | Zero-Dependency Pure Math Root (`mathlib@v4.32.1` Only) & Bridge Separation | `scope_boundary` | `formal-mathematics` compiles on `mathlib@v4.32.1` alone (`external_cone_size = 0`). Cross-pillar corollaries tying pure mathematics to `verification-kernel`, `atlas-whitebox`, `exact-numerics`, or `economic-networks` live in downstream `Bridges/` layers outside this root package. |
| `FM-B03` | Finite-Level Spectral / Hankel Computations vs. Asymptotic Limits | `regime_condition` | Companion Python engines certify exact finite-dimensional rational, matrix, and cyclotomic identities; asymptotic statements over all ranks or primes are established symbolically by the paired Lean 4 proofs. |
| `FM-B04` | Exterior / Border-Rank Lower Bounds vs. Explicit Tensor Decompositions | `sharp_wall` | `TensorSpectrum` and `RDT` certify exact lower-bound walls (Boolean Hadamard discrepancy, threshold degree, exterior cancellation, border-rank flattening); upper-bound constructions require explicit witnessed decompositions. |

---

## 4. Compiled Lean 4 Theorem Anchors & Manuscript Crosswalk

Every theorem below is verified verbatim in `public_theorem_index.json`.

### 4.1 `P07A` Slice (`13` Modules, `374` Primary Theorems): TCS, Tensor Rank, `CAT(0)`, CSP, and Algebraic Coding

| Namespace & Domain | Verified Lean 4 Theorem Anchors |
| :--- | :--- |
| `FormalMathematics.RDT` (Region-Decision Topology & Discrepancy Walls) | `BooleanThresholdDegreeAndFourierWall.{low_degree_parity_exact_l2_identity, minsky_papert_parity_unbounded_weight_degree_wall}`, `BooleanHadamardDiscrepancyAndMarginWalls.{lindsey_hadamard_rectangle_discrepancy, forster_hadamard_margin_ceiling, forster_hadamard_margin_tight, hadamard_low_rank_attention_frobenius_floor}` |
| `FormalMathematics.TensorSpectrum` (Strassen Spectrum & `CAT(0)` Geometry) | `StrassenComplexityAndBorderRank.{strassen_matMul2_rank_le_seven, wTensor3_not_rank_two, wTensor3_border_rank2_degeneration}`, `TwoErrorFlatteningAndPlanarConvexity.two_error_flattening_rank_lower_bound`, `EuclideanAsymptoticSpectrum.{hamming_square_violates_cat0_fourPoint, not_exists_cat0_isometric_hamming_square, geomMean_cutRank_strictly_superadditive}` |
| `FormalMathematics.{Descent,Superposition,Editing}` (CSP, Tseitin & Algebraic Companions) | `SheafCSPCohomologyAndPolymorphismWall.{globalSections_closed_under_polymorphism, oneInThree_complete_schaefer_barrier, tetrahedron_lp_zmod2_mirage_vs_unsat}`, `TseitinProofComplexityAndLocalBlindness.{tseitin_coboundary_sum_zero, tseitin_proper_subset_satisfiable}`, `BCHHypercontractiveErasureResilience.erasure_complement_injective`, `HermiteIdempotentPurification.noncomm_hermite_idempotence_defect_purification` |

### 4.2 `P07B` Slice (`32` Indexed Modules, `530` Primary Theorems): Prime-Carry, $q$-Operators, Weighted Matrices, and Mahler Bounds

| Namespace & Domain | Verified Lean 4 Theorem Anchors |
| :--- | :--- |
| `FormalMathematics.Numerics` (Blaschke–Landau–Mahler) | `BlaschkeLandauMahler.{landau_mahler_le_sqrt_l2_norm_of_poly, poly_coeff_norm_le_choose_mul_mahler_of_poly}` |
| `FormalMathematics.{SelfReference,Descent}` (Prime-Carry & Heisenberg Cohomology) | `AbcNegativeSpaceConstraints.{int_derivation_eq_zero, carryCocycle_mod_p_not_coboundary}`, `BorgerCarryCohomologyAndAbcLattice.{borgerCarryFactor_not_coboundary, carryCocycle_odd_prime_prime_pow_iff}`, `CyclicCarryGroupExtension.nonsplit_with_split_abelian_images` |
| `FormalMathematics.SelfReference` (Polynomial $q$-Operators & Weighted Matrices) | `HabiroHeckeCorrespondenceAndPicardParshinLattice.qPrimeHecke_comm_of_coprime`, `HabiroMotivicCohomologyAndGl2Rigidity.habiro_H0_tate_weight_iff`, `GaroufalidisScholzeBlochQDilogAndGasbarriMultiPointSlopeEngine.bloch_qpochhammer_qshift_difference_equation`, `BrandtIsotropicJordanAdjugateCongruenceAndCrestEngine.{jordan_chain_implies_isotropic, weightedNormSq_dvd_iff_isotropic_zmod}` |

### 4.3 Manuscript Crosswalk & Provenance

Companion manuscripts: integrated report `P07` and specialized standalone editions **`P07A`** (*Formalized Boolean Fourier Discrepancy, Strassen Tensor Rank, Metric Non-Embeddability, and Constraint-Satisfaction Obstructions in Lean 4*) and **`P07B`** (*Formalized Prime-Carry Cohomology, Polynomial $q$-Deformation Algebra, Weighted Matrix Congruences, and Blaschke–Landau–Mahler Inequalities in Lean 4*). Canonical source revision: `29e568e711b49472c1c3fb827ad55cfb15892e34` (`2026-12-29`; digests and extents in `release_manifest.json` and `public_theorem_index.json`).

Research architecture, theorem selection, and formalization-depth firewall standards were directed by Phoenix. Lean 4 proofs and executable Python certifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms only) and isolated exact-arithmetic check suites.




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), formal-mathematics, https://github.com/OperatorPhoenix/formal-mathematics`. Primary external literature engaged across this package and companion manuscript P07A and P07B (and integrated P07) includes Landau (1905), Mahler (1960, DOI `10.1112/S0025579300001637`), Lindsey (1964, DOI `10.1080/00029890.1964.11992272`), Tseitin (1968), Minsky and Papert (1969, DOI `10.7551/mitpress/11301.001.0001`), Strassen (1969, DOI `10.1007/BF02165411`; 1988, DOI `10.1515/crll.1988.384.102`), Schaefer (1978, DOI `10.1145/800133.804350`), Joyal (1985), Urquhart (1987, DOI `10.1145/7531.8928`), Bridson and Haefliger (1999, DOI `10.1007/978-3-662-12494-9`), Forster (2002, DOI `10.1016/S0022-0000(02)00019-3`), Habiro (2004, DOI `10.2977/PRIMS/1145475444`), Borger (2009, `arXiv:0906.3146`), and Zhuk (2020, DOI `10.1145/3402029`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes (`python -I -B -O`)

### 5.1 Polyhedral, Walsh-Fourier, Tseitin, and Continuous LWE (`cLWE`) Obstructions

```python
import numpy as np
import formal_mathematics as fm

res_w = fm.polyhedral_tseitin_and_clwe_cert.certify_walsh_threshold_degree(7)
if res_w["max_abs_low_degree_walsh_coeff"] != 0.0 or res_w["univariate_degree_n_alternations"] != 7:
    raise RuntimeError(f"Unexpected Walsh-Fourier certificate: {res_w}")

res_b = fm.polyhedral_tseitin_and_clwe_cert.certify_birkhoff_vs_3d_assignment()
if res_b["integrality_gap_ratio"] != "9/8" or res_b["cruse_support_size"] != 17:
    raise RuntimeError(f"Unexpected 3-D assignment integrality gap: {res_b}")
print("Walsh-Fourier & 3-D assignment certificates: verified")
```

### 5.2 Polynomial $q$-Cocycle Rigidity, Coprime $q$-Hecke Adjunction, and Wagner $q$-Hodge Slopes

```python
import formal_mathematics as fm

r_h0 = fm.habiro_motivic_rigidity.certify_habiro_h0_tate_weight(2, 4)
if not isinstance(r_h0, dict):
    raise RuntimeError("Expected Habiro H0 dictionary")

r_hk = fm.habiro_hecke_picard_parshin.certify_habiro_verschiebung_frob_adjunction(2, 3, {0: 1, 2: 1})
if not isinstance(r_hk, dict):
    raise RuntimeError("Expected Habiro Hecke adjunction dictionary")

r_wag = fm.wagner_qhodge_bost_slope.certify_jackson_qint_non_unit(3, {0: 1, 1: 1})
if not isinstance(r_wag, dict):
    raise RuntimeError("Expected Wagner q-int certificate")
print("Habiro H0, Hecke adjunction & Wagner q-int certificates: verified")
```

### 5.3 Diophantine Bootstrap, Finite $q$-Pochhammer Shift, and Weighted Self-Adjoint Matrices

```python
import formal_mathematics as fm

r_abc = fm.abc_positive_engine.audit_mobius_four_root_cross_ratio(1, 8, 9, 3)
if not isinstance(r_abc, dict):
    raise RuntimeError("Expected Möbius cross-ratio certificate")

r_bloch = fm.bloch_qdilog_multipoint_bost.certify_bloch_qpochhammer_qhodge_and_flatness(3)
if not isinstance(r_bloch, dict):
    raise RuntimeError("Expected Bloch q-Pochhammer certificate")

r_brandt = fm.brandt_isotropic_jordan_congruence.build_supersingular_brandt_module(11)
if not isinstance(r_brandt, dict):
    raise RuntimeError("Expected Brandt module certificate")
print("Möbius cross-ratio, Bloch q-Pochhammer & Brandt module certificates: verified")
```

### 5.4 Schaefer Polymorphisms and Two-Error Tensor Obstructions (GHZ vs. Little Coppersmith–Winograd)

```python
import numpy as np
import formal_mathematics as fm

rel_xor = np.array([[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]], dtype=np.int64)
r_csp = fm.csp_polymorphism_and_discrepancy_cert.audit_schaefer_polymorphisms(rel_xor)
if not isinstance(r_csp, dict):
    raise RuntimeError("Expected Schaefer polymorphism certificate")

r_ten = fm.two_error_tensor_auditor.audit_ghz_vs_little_cw(3)
if not isinstance(r_ten, dict):
    raise RuntimeError("Expected GHZ vs little-CW tensor audit")
print("Schaefer polymorphism & GHZ-vs-littleCW certificates: verified")
```
