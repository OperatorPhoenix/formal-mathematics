# formal-mathematics

**Machine-checked obstruction theorems and exact rational certifiers for Boolean Fourier discrepancy, tensor rank, metric geometry, constraint satisfaction, and prime-carry algebra.**

Local consistency and finite-rank relaxations often fail to lift into global solutions, and informal expositions frequently blur normalization constants, dimension quantifiers, or the line between unconditional algebra and conditional Diophantine hypotheses. `formal-mathematics` is a standalone Lean 4 library paired with exact integer, rational, and cyclotomic Python certifiers. Use it to cite zero-`sorry` obstruction theorems with verified constants, rule out doomed relaxations or metric embeddings before attempting a construction, and test finite instances with zero floating-point slack.

> Lean 4 theorem anchors, `lakefile.toml` setup, certifier schemas, and boundary specs are in [REFERENCE.md](REFERENCE.md).

---

## Where Local Consistency Fails to Lift Globally

Four flagship obstructions in this library show why a relaxation can pass every local, linear, or limiting check and still collapse globally:

| Domain | Local or Relaxed Solution | Exact Global Obstruction Proved Here |
| :--- | :--- | :--- |
| Constraint satisfaction (`1-in-3-SAT`) | 4-face tetrahedron passes pairwise consistency, real LP at $x = (1/3, 1/3, 1/3, 1/3)$, and $\mathbb{Z}/2\mathbb{Z}$ at $(1, 1, 1, 1)$ | Summing the 4 faces over $\mathbb{Z}$ gives $3\sum x_v = 4$ ($3 \nmid 4$): **no integer or Boolean solution**, and `1-in-3-SAT` refutes all 6 tractable Schaefer classes |
| Algebraic complexity (3-tensors) | The $2 \times 2 \times 2$ `W`-tensor is the limit of rank-2 tensors $W(\varepsilon) = \varepsilon^{-1}((e_0+\varepsilon e_1)^{\otimes 3} - e_0^{\otimes 3})$ | Its exact tensor rank is **3** (nilpotent slice ratio $M_0^{-1} M_1$), so tensor rank is not lower-semicontinuous |
| Metric geometry (`CAT(0)` spaces) | The 4-point Hamming square has normalized $\ell_1$ edges ($1/2$) and diagonals ($1$) | $d(00, 11)^2 + d(01, 10)^2 = 2 > 1 = 4(1/2)^2$ breaks the `CAT(0)` 4-point inequality: **no isometric `CAT(0)` embedding exists** |
| Prime-carry & Heisenberg cohomology | Every $\mathbb{Z}$-derivation vanishes, and every abelian pushout of the finite Heisenberg $H(\mathbb{Z}/p\mathbb{Z})$ carry extension splits | The Witt/Borger carry 2-cocycle $C_p(a, b) \bmod p$ is a **non-coboundary** in group cohomology, and the non-abelian Heisenberg extension fails to split |

Beyond those four obstructions, the Boolean Fourier and complexity modules formalize Walsh parity orthogonality ($\mathbb{E}[(P - \chi_{\text{all}})^2] = 1 + \mathbb{E}[P^2] \ge 1$), unbounded-weight Minsky–Papert sign walls, and Lindsey monochromatic rectangle bounds ($|A||B| \le N$). They also prove Forster's dimension-free Hadamard margin ceiling ($\gamma \le 1/\sqrt{N}$ in any Euclidean dimension, tight at $d = N$) and rank-$r$ Frobenius floors $(N - r)N$. The tensor and polyhedral modules add Strassen's 3-tensor semiring, explicit rank-7 $2 \times 2$ matrix multiplication with flattening lower bound $\ge 4$, two-error perturbed-identity rank floors, and 2D Birkhoff integrality beside the `9/8` fractional gap in 3D axial assignment.

On the proof-complexity and algebra side, the library proves Tseitin coboundary odd-charge unsatisfiability versus rooted spanning-tree local satisfiability, hypercontractive erasure resilience, and noncommutative Hermite idempotence purification $P_k(X)^2 - P_k(X) = (X^2 - X)^k Q(X)$. Complex-analysis and operator modules add Blaschke unit-circle reflection, Landau's $L^2$ Mahler bound ($M(P) \le \|P\|_2$, e.g. $P(z) = z - 2 \implies M(P) = 2 \le \sqrt{5}$), and Vieta coefficient bounds. They also prove coprime polynomial $q$-Hecke commutation and isotropic Jordan-chain criteria ($\|v\|_w^2 \equiv 0 \pmod q$) for weighted self-adjoint integer matrices.

---

## Quickstart

```bash
pip install formal-mathematics
python -m formal_mathematics self-check
```

```python
import numpy as np
import formal_mathematics as fm

# 1. Exact Walsh-Fourier parity wall (degree < 7 has zero parity correlation, 7 sign alternations)
res_w = fm.polyhedral_tseitin_and_clwe_cert.certify_walsh_threshold_degree(7)
print("Low-degree parity coeff:", res_w["max_abs_low_degree_walsh_coeff"],
      "| alternations:", res_w["univariate_degree_n_alternations"])

# 2. Exact 2D Birkhoff integrality vs. 3D axial assignment 9/8 fractional integrality gap
res_b = fm.polyhedral_tseitin_and_clwe_cert.certify_birkhoff_vs_3d_assignment()
print("3D assignment integrality gap:", res_b["integrality_gap_ratio"],
      "| Cruse support:", res_b["cruse_support_size"])

# 3. Schaefer polymorphism contrast: 3-XOR (tractable affine Mal'tsev) vs. 1-in-3-SAT (no tractable class)
rel_xor = np.array([[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]], dtype=np.int64)
rel_1in3 = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
print("3-XOR   :", fm.csp_polymorphism_and_discrepancy_cert.audit_schaefer_polymorphisms(rel_xor)["tractable_classes"])
print("1-in-3  :", fm.csp_polymorphism_and_discrepancy_cert.audit_schaefer_polymorphisms(rel_1in3)["tractable_classes"])
```

For Lean 4 consumers (see [REFERENCE.md](REFERENCE.md) for the `lakefile.toml` dependency block):

```bash
lake build FormalMathematics --wfail
```

---

## Scope, Precision, and Open Conjectures

Compiled `.olean` binder inspection separates universally quantified laws (Forster's ceiling, Hamming-square non-embeddability, Schaefer's barrier, Landau's Mahler bound) from finite witnesses (Strassen's $2 \times 2$ rank-7 restriction and fixed-degree polynomial checks). On the Python side, rational Simplex, $\mathbb{Q}$-RREF ranks, Birkhoff decompositions, integer-power bounds, and cyclotomic checks run in exact arithmetic with zero floating-point slack. Any transcendental floating-point summary remains a non-governing diagnostic.

Several modules prove unconditional theorems over $\mathbb{Z}[q]$, $\mathbb{Z}[a, b]$, and weighted self-adjoint integer matrices while carrying historical names such as Habiro, Brandt, Petersson, or Frey. Those modules do not formalize completed Habiro rings, Drinfeld shtukas, hyperbolic modular integrals, elliptic schemes, or quaternion Eichler orders. Conditional real-inequality reductions (such as effective `abc` implying effective Roth) state their assumed inequalities as hypotheses. Nothing here proves the `abc` conjecture, Roth's theorem, Mordell's conjecture, $\mathrm{P} \neq \mathrm{NP}$, or $\omega < \log_2 7$.

See [REFERENCE.md](REFERENCE.md) for the three-tier formalization-depth table, exact Lean 4 theorem anchors, and extended certifier recipes.

---

## Neighbors in the Collection

Pairwise consistency, linear relaxations, and abelian quotients frequently hide a global cohomological, spectral, or metric wall. That pattern connects this pure Mathlib root to discrete clearing and Hodge failures in financial networks, low-rank and floating-point walls in neural verification, and hidden cycle frustration in multi-agent federations.

- Companion papers **`P07A`** (Boolean Fourier, Forster/Lindsey, Strassen tensor rank, `CAT(0)` Hamming obstruction, Schaefer/Tseitin) and **`P07B`** (prime-carry Borger $H^2$, polynomial $q$-operators, weighted matrix congruences, Blaschke–Landau–Mahler) in [OperatorPhoenix/open-library](https://github.com/OperatorPhoenix/open-library).
- Adjacent repositories: [OperatorPhoenix/economic-networks](https://github.com/OperatorPhoenix/economic-networks), [OperatorPhoenix/verification-kernel](https://github.com/OperatorPhoenix/verification-kernel), and [OperatorPhoenix/exact-numerics](https://github.com/OperatorPhoenix/exact-numerics).
- Full specification in [REFERENCE.md](REFERENCE.md) · `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`) · Citation metadata in `CITATION.cff`.
