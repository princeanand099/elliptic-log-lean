# EllipticLog — Lean 4 Formalization of *Irrationality Exponents of Real Elliptic Logarithms*

Complete, zero-`sorry`, zero-external-axiom, zero-warning Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of the two main theorems of *Irrationality Exponents of Real Elliptic Logarithms*:

- **Theorem 1.1 (`EllipticLog.thm_cm`)**: For a nonsingular elliptic curve $E/\mathbb{Q}$ with complex multiplication by an order in an imaginary quadratic field $F$, a nonzero $\mathbb{Q}$-rational invariant differential $\omega_E$, and $P \in E(F)$, every nonzero real elliptic logarithm $u \in \mathbb{R}\setminus\{0\}$ with $\exp_{E,\omega_E}(u) = P$ is irrational and has irrationality exponent $\mu(u) = 2$.
- **Theorem 1.2 (`EllipticLog.thm_general`)**: For any nonsingular elliptic curve $E/\mathbb{Q}$, nonzero $\mathbb{Q}$-rational invariant differential $\omega_E$, and $P \in E(\mathbb{Q})$, every nonzero real elliptic logarithm $u \in \mathbb{R}\setminus\{0\}$ with $\exp_{E,\omega_E}(u) = P$ is irrational and satisfies $2 \le \mu(u) \le 3$.

## Verification

```bash
# 1. Verify locked problem statements
sha256sum -c statement_lock.sha256

# 2. Build library and solution (0 warnings)
lake build EllipticLog Solution

# 3. Audit axioms (strictly [propext, Classical.choice, Quot.sound])
lake env lean AuditAxioms.lean

# 4. Run Lean comparator kernel check
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
