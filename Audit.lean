import KServer

#print axioms KServer.det_sym2Map
#print axioms KServer.val_sum_fresh
#print axioms KServer.val_initial_det
#print axioms KServer.mu_mul_left
#print axioms KServer.mu_le_of_nonneg_comb
#print axioms KServer.mu_fromBlocks_zero
#print axioms KServer.wfa_accounting
#print axioms KServer.exists_det_one_normalize
#print axioms KServer.val_det_replaceRow0
#print axioms KServer.old_potential_le
#print axioms KServer.new_potential_ge
#print axioms KServer.new_potential_eq
#print axioms KServer.extended_cost_le
#print axioms KServer.extended_cost_eq
#print axioms KServer.terminal_bound
#print axioms KServer.initial_potential_eq
#print axioms KServer.extended_cost_theorem
#print axioms KServer.wfa_sharp_bound
#print axioms KServer.k_server_conjecture

-- Anti-vacuity witness: construct a concrete 3-point uniform metric space, k = 2, and a real WFA trajectory!
noncomputable example : ∃ (d : KServer.MetricData (Fin 3))
    (c0 : KServer.Config (Fin 3) 2) (reqs : ℕ → Fin 3)
    (W : KServer.WfaTrajectory (by omega : 1 ≤ 2) d c0 reqs),
    True := by
  let d : KServer.MetricData (Fin 3) :=
    { dist := fun x y => if x = y then 0 else 1
      dist_self := fun x => by simp
      dist_symm := fun x y => by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z => by
        by_cases h1 : x = z <;> by_cases h2 : x = y <;> by_cases h3 : y = z <;> simp_all }
  let c0 : KServer.Config (Fin 3) 2 := ⟨{0, 1}, by decide⟩
  let reqs : ℕ → Fin 3 := fun _ => 0
  let W : KServer.WfaTrajectory (by omega : 1 ≤ 2) d c0 reqs :=
    { cfg := fun _ => c0
      init := rfl
      serves := fun _ => by simp [c0, reqs]
      minimizes := fun t Y hrY => by
        rw [KServer.configDist_self, add_zero]
        exact KServer.workFn_lipschitz (by omega) d c0 reqs (t + 1) c0 Y }
  exact ⟨d, c0, reqs, W, trivial⟩
#print axioms KServer.exists_wfaTrajectory
#print axioms KServer.k_server_conjecture_forall
