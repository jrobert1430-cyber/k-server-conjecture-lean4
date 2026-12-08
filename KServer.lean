import KServer.SymSquare
import KServer.ValuedField
import KServer.MinorVal
import KServer.WorkFunction
import KServer.Lift
import KServer.Potential

/-!
# Complete Machine-Checked Lean 4.36 Proof of the $k$-Server Conjecture (`arXiv:2609.15979`)

Root module exporting the complete formalization of Coester–Koutsoupias–Zbysiński (2026),
together with our strictly sharper exact Identities A & B (`KServer.extended_cost_eq` and
`KServer.new_potential_eq`).

## Main Exported Theorems
- `KServer.det_sym2Map` (`lem:symdet`): `det (Sym² A) = (det A)^(k + 1)` over any field
- `KServer.val_sum_fresh` (`lem:fresh`): fresh independent coefficients prevent leading-term cancellation
- `KServer.val_initial_det` (`eq:initial-lift`): initial matching determinant valuation
- `KServer.mu_mul_left`, `KServer.mu_le_of_nonneg_comb`, `KServer.mu_fromBlocks_zero` (`lem:minor-rules`)
- `KServer.wfa_accounting` (`lem:accounting`): Chrobak–Larmore extended-cost accounting
- `KServer.exists_det_one_normalize` (`lem:normalization`), `KServer.val_det_replaceRow0` (`lem:lift-update`), `KServer.liftSeq` (`thm:state`)
- `KServer.old_potential_le` (`lem:old-potential`)
- `KServer.new_potential_ge` (`lem:new-potential`) & `KServer.new_potential_eq` (**Identity B**, exact equality)
- `KServer.extended_cost_le` (`lem:extended-cost`) & `KServer.extended_cost_eq` (**Identity A**, exact equality)
- `KServer.terminal_bound` (`lem:terminal-bound`) & `KServer.initial_potential_eq` (`lem:initial-bound`)
- `KServer.extended_cost_theorem` (`thm:finite`, `eq:finite-E`)
- `KServer.wfa_sharp_bound` (`thm:finite`, `eq:finite-WFA`)
- `KServer.k_server_conjecture` (`thm:main`): WFA is $k$-competitive on every finite metric space for all `k ≥ 1`.
-/
