# A Complete Lean 4 Formalization of the $k$-Server Conjecture, Sharper Work-Function Identities & Weighted 3-Server Obstruction

**Author:** Josh Roberts  
**Repository:** https://github.com/jrobert1430-cyber/k-server-conjecture-lean4  
**Toolchain:** Lean `v4.36.0` · Mathlib `fc4f59e5` · Default `maxHeartbeats` (`200,000`) · `0 sorry` · Strictly `[propext, Classical.choice, Quot.sound]`

## Summary of Main Results

1. **First Complete Lean 4 Formalization of the $k$-Server Conjecture (`3,612` LOC, `16.74s` fresh build):**
   - Formalizes `KServer.k_server_conjecture_forall` (following Coester–Koutsoupias–Zilles, `arXiv:2609.15979`) over **arbitrary real-valued finite pseudometrics** (`MetricData`) and every $k \ge 1$ using a self-contained non-Archimedean valuation-lift engine over `HahnSeries ℝ (FractionRing (MvPolynomial ... ℚ))` (`KServer/ValuedField.lean`, `KServer/MinorVal.lean`) and a standalone proof of Schläfli's symmetric-square determinant identity `det (sym2Map A) = (det A) ^ (k + 1)` (`KServer/SymSquare.lean`).
   - All `21/21` exported theorems pass macro-immune out-of-band `trustLevel := 0` `Lean.importModules` + `Lean.collectAxioms` inspection with `0` forbidden tokens and `14/14` core theorems verified on the load-bearing kernel dependency DAG.
2. **Sharper Exact Identities A & B (`KServer/Potential.lean`):**
   - Proves exact closed-form equalities `extended_cost_eq` ($\mathrm{ExtCost}_t = \mu(\widehat{H}) - \mu(H)$) and `new_potential_eq` ($\Psi_t = \mu(\widehat{\mathcal{Q}}) + \mu(\widehat{H})$), strictly sharpening Lemmas 4.2–4.3 and yielding closed-form 2-step potential dynamics directly.
3. **Exact Integer-Certified Weighted 3-Server Determinant-Lift No-Go (`verify/weighted_k3_obstruction_cert.py`):**
   - Proves that any $3\times 3$ determinant lift $U(x,y,z) = \det(q^{(1)}_x, q^{(2)}_y, q^{(3)}_z)$ over any valued field forces every fixed-$z_0$ slice to have rank $\le 2$ (hence tropically singular $3\times 3$ submatrices), and exhibits exact integer-certified tropically nonsingular $3\times 3$ slices on $U_7$ (`w=(1,2,5)`, gap `1`) and $M_7$ (`w=(1,2,5)` gap `2`; `w=(1,4,16)` gap `3`), alongside exact integer Bellman–Ford tightness of $(6W+2)/(W+1)$ for weighted 2-server on $U_3$ (`W=3..7`).

## Module Structure

| File | LOC | Role |
|---|---:|---|
| `KServer/SymSquare.lean` | 424 | Symmetric-square representation `sym2Map` & Schläfli `det_sym2Map` |
| `KServer/ValuedField.lean` | 607 | Non-Archimedean `HahnSeries ℝ` valued field over multivariate rationals |
| `KServer/MinorVal.lean` | 256 | Matrix minor valuation `mu` & tropical determinant inequalities |
| `KServer/WorkFunction.lean` | 555 | Arbitrary `ℝ`-valued finite pseudometrics, `configDist`, `workFn`, `WfaTrajectory` |
| `KServer/Lift.lean` | 604 | Generic valuation-ring determinant lift of work functions |
| `KServer/Potential.lean` | 1,092 | Exact Identities A & B (`extended_cost_eq`, `new_potential_eq`), `wfa_sharp_bound`, `k_server_conjecture` |
| `KServer.lean` | 29 | Top-level public exports (`KServer.k_server_conjecture_forall`) |
| `Audit.lean` | 45 | Concrete non-vacuity witness (`3`-point uniform metric, `k=2`, WFA trajectory) |
| `verify/weighted_k3_obstruction_cert.py` | — | Zero-float exact integer verifier for Weighted 3-Server No-Go & Weighted 2-Server $U_3$ |

## Reproduction

```bash
# Lean 4.36 formalization (compiles cleanly at default 200k heartbeats)
lake build

# Exact integer Weighted 3-Server No-Go & Weighted 2-Server tightness
python3 verify/weighted_k3_obstruction_cert.py
```

## AI-Assistance Disclosure

In preparing this Lean 4 formalization, manuscript, and exact verification suite, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with proof structuring, Mathlib API search, and verification engineering. Every formal claim is mechanically verified by the Lean `v4.36.0` kernel (`trustLevel := 0`, standard axioms only) and exact integer Python arithmetic; no LLM or external service is required to reproduce any result.

## License

Dual-licensed: Lean 4 code and verification scripts under **Apache-2.0**, manuscript prose (`paper/`) under **CC-BY-4.0**. See `LICENSE`.
