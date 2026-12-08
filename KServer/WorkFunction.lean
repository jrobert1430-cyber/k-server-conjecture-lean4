import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import KServer.SymSquare

/-!
# The $k$-Server Problem, Work Function, and Extended-Cost Accounting (`arXiv:2609.15979`, Section 1.1 & Appendix A)

We formalize finite pseudometric spaces `MetricData M`, $k$-server configurations `Config M k`,
configuration distance `configDist`, clique weight `cliqueWeight`, the work function recurrence
`workFn`, extended cost `extCost`, the 1-Lipschitz property of work functions, both general and
lazy Work Function Algorithm (WFA) steps, and the Chrobak–Larmore extended-cost accounting lemma
(`lem:accounting`).
-/

namespace KServer

open BigOperators

/-- A pseudometric `dist` on a location label set `M`. -/
structure MetricData (M : Type*) where
  dist : M → M → ℝ
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

lemma MetricData.dist_nonneg {M : Type*} (d : MetricData M) (x y : M) : 0 ≤ d.dist x y := by
  have h := d.dist_triangle x y x
  rw [d.dist_self, d.dist_symm y x] at h
  linarith

/-- A $k$-server configuration is a $k$-element subset of `M`. -/
abbrev Config (M : Type*) (k : ℕ) := { X : Finset M // X.card = k }

section ConfigOps

variable {M : Type*} [DecidableEq M] {k : ℕ}

lemma config_equiv_nonempty (X Y : Config M k) : (Finset.univ : Finset (X.1 ≃ Y.1)).Nonempty := by
  have hcard : Fintype.card X.1 = Fintype.card Y.1 := by
    simp [X.2, Y.2]
  exact ⟨Fintype.equivOfCardEq hcard, Finset.mem_univ _⟩

/-- Minimum matching distance `D(X, Y)` between two $k$-server configurations. -/
noncomputable def configDist (d : MetricData M) (X Y : Config M k) : ℝ :=
  (Finset.univ : Finset (X.1 ≃ Y.1)).inf' (config_equiv_nonempty X Y)
    fun e => ∑ x : X.1, d.dist x.1 (e x).1

lemma configDist_le (d : MetricData M) (X Y : Config M k) (e : X.1 ≃ Y.1) :
    configDist d X Y ≤ ∑ x : X.1, d.dist x.1 (e x).1 :=
  Finset.inf'_le _ (Finset.mem_univ e)

lemma exists_equiv_configDist (d : MetricData M) (X Y : Config M k) :
    ∃ e : X.1 ≃ Y.1, ∑ x : X.1, d.dist x.1 (e x).1 = configDist d X Y := by
  rcases Finset.exists_mem_eq_inf' (config_equiv_nonempty X Y)
    (fun e : X.1 ≃ Y.1 => ∑ x : X.1, d.dist x.1 (e x).1) with ⟨e, _, he⟩
  exact ⟨e, he.symm⟩

lemma configDist_nonneg (d : MetricData M) (X Y : Config M k) : 0 ≤ configDist d X Y := by
  rcases exists_equiv_configDist d X Y with ⟨e, he⟩
  rw [← he]
  exact Finset.sum_nonneg fun x _ => d.dist_nonneg _ _

lemma configDist_self (d : MetricData M) (X : Config M k) : configDist d X X = 0 := by
  apply le_antisymm
  · calc configDist d X X ≤ ∑ x : X.1, d.dist x.1 (Equiv.refl X.1 x).1 :=
          configDist_le d X X (Equiv.refl _)
      _ = 0 := by simp [d.dist_self]
  · exact configDist_nonneg d X X

lemma configDist_symm (d : MetricData M) (X Y : Config M k) :
    configDist d X Y = configDist d Y X := by
  have hle : ∀ A B : Config M k, configDist d A B ≤ configDist d B A := by
    intro A B
    rcases exists_equiv_configDist d B A with ⟨e, he⟩
    rw [← he]
    calc configDist d A B ≤ ∑ a : A.1, d.dist a.1 (e.symm a).1 := configDist_le d A B e.symm
      _ = ∑ b : B.1, d.dist (e b).1 b.1 := by
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun b _ => by simp
      _ = ∑ b : B.1, d.dist b.1 (e b).1 :=
          Finset.sum_congr rfl fun b _ => d.dist_symm _ _
  exact le_antisymm (hle X Y) (hle Y X)

lemma configDist_triangle (d : MetricData M) (X Y Z : Config M k) :
    configDist d X Z ≤ configDist d X Y + configDist d Y Z := by
  rcases exists_equiv_configDist d X Y with ⟨e₁, he₁⟩
  rcases exists_equiv_configDist d Y Z with ⟨e₂, he₂⟩
  rw [← he₁, ← he₂]
  calc configDist d X Z ≤ ∑ x : X.1, d.dist x.1 ((e₁.trans e₂) x).1 :=
        configDist_le d X Z (e₁.trans e₂)
    _ ≤ ∑ x : X.1, (d.dist x.1 (e₁ x).1 + d.dist (e₁ x).1 (e₂ (e₁ x)).1) :=
        Finset.sum_le_sum fun x _ => d.dist_triangle _ _ _
    _ = (∑ x : X.1, d.dist x.1 (e₁ x).1) + ∑ x : X.1, d.dist (e₁ x).1 (e₂ (e₁ x)).1 :=
        Finset.sum_add_distrib
    _ = (∑ x : X.1, d.dist x.1 (e₁ x).1) + ∑ y : Y.1, d.dist y.1 (e₂ y).1 := by
        rw [Equiv.sum_comp e₁ (fun y : Y.1 => d.dist y.1 (e₂ y).1)]

/-- Matching distance between images of two injective `Fin k → M` maps equals the minimum
over `Equiv.Perm (Fin k)`. -/
lemma configDist_of_inj (d : MetricData M) {s x : Fin k → M}
    (hs : Function.Injective s) (hx : Function.Injective x)
    (X Y : Config M k)
    (hX : X.1 = Finset.univ.image s) (hY : Y.1 = Finset.univ.image x) :
    configDist d X Y =
      (Finset.univ : Finset (Equiv.Perm (Fin k))).inf' Finset.univ_nonempty
        fun σ => ∑ i : Fin k, d.dist (s i) (x (σ i)) := by
  let eX : Fin k ≃ X.1 :=
    Equiv.ofBijective
      (fun i => ⟨s i, by rw [hX]; exact Finset.mem_image_of_mem s (Finset.mem_univ i)⟩)
      ⟨fun i j h => hs (congrArg Subtype.val h), fun ⟨m, hm⟩ => by
        rw [hX] at hm
        rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  let eY : Fin k ≃ Y.1 :=
    Equiv.ofBijective
      (fun i => ⟨x i, by rw [hY]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
      ⟨fun i j h => hx (congrArg Subtype.val h), fun ⟨m, hm⟩ => by
        rw [hY] at hm
        rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩⟩
  have heX : ∀ i : Fin k, (eX i).1 = s i := fun i => rfl
  have heY : ∀ i : Fin k, (eY i).1 = x i := fun i => rfl
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro σ _
    let e : X.1 ≃ Y.1 := (eX.symm.trans σ).trans eY
    calc configDist d X Y ≤ ∑ u : X.1, d.dist u.1 (e u).1 := configDist_le d X Y e
      _ = ∑ i : Fin k, d.dist (eX i).1 (e (eX i)).1 := (Equiv.sum_comp eX _).symm
      _ = ∑ i : Fin k, d.dist (s i) (x (σ i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [e, heX, heY]
  · rcases exists_equiv_configDist d X Y with ⟨e, he⟩
    rw [← he]
    let σ : Equiv.Perm (Fin k) := (eX.trans e).trans eY.symm
    calc (Finset.univ : Finset (Equiv.Perm (Fin k))).inf' Finset.univ_nonempty
            (fun τ => ∑ i : Fin k, d.dist (s i) (x (τ i)))
        ≤ ∑ i : Fin k, d.dist (s i) (x (σ i)) := Finset.inf'_le _ (Finset.mem_univ σ)
      _ = ∑ i : Fin k, d.dist (eX i).1 (e (eX i)).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : x (σ i) = (e (eX i)).1 := by
            rw [← heY (σ i)]; simp [σ]
          rw [heX, h1]
      _ = ∑ u : X.1, d.dist u.1 (e u).1 := Equiv.sum_comp eX (fun u : X.1 => d.dist u.1 (e u).1)

/-- Replace element `x ∈ X` by `r ∉ X` to form `X - x + r`. -/
def replaceConfig (X : Config M k) {x r : M} (hx : x ∈ X.1) (hr : r ∉ X.1) : Config M k :=
  ⟨insert r (X.1.erase x), by
    have hr' : r ∉ X.1.erase x := fun h => hr (Finset.mem_of_mem_erase h)
    have hcard : X.1.card = k := X.2
    rw [Finset.card_insert_of_notMem hr', Finset.card_erase_of_mem hx]
    have hpos : 0 < X.1.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega⟩

/-- Auxiliary induction for exact single-swap matching distance:
any bijection `S ≃ insert r (S.erase u₀)` has total distance at least `d(u₀, r)`. -/
private lemma sum_dist_ge_of_equiv_replace (d : MetricData M) :
    ∀ (n : ℕ) (S : Finset M), S.card = n →
      ∀ {u₀ r : M}, u₀ ∈ S → r ∉ S →
      ∀ (e : S ≃ (insert r (S.erase u₀) : Finset M)),
        d.dist u₀ r ≤ ∑ u : S, d.dist u.1 (e u).1
  | 0, S, hcard, u₀, _, hu₀, _, _ => by
      have := Finset.card_pos.mpr ⟨u₀, hu₀⟩
      omega
  | n + 1, S, hcard, u₀, r, hu₀, hr, e => by
      let v : M := (e ⟨u₀, hu₀⟩).1
      have hv_mem : v ∈ insert r (S.erase u₀) := (e ⟨u₀, hu₀⟩).2
      by_cases hvr : v = r
      · calc d.dist u₀ r = d.dist u₀ (e ⟨u₀, hu₀⟩).1 := congrArg (d.dist u₀) hvr.symm
          _ ≤ ∑ u : S, d.dist u.1 (e u).1 :=
              Finset.single_le_sum (fun u _ => d.dist_nonneg _ _) (Finset.mem_univ (⟨u₀, hu₀⟩ : S))
      · have hv_erase : v ∈ S.erase u₀ := (Finset.mem_insert.mp hv_mem).resolve_left hvr
        let S' : Finset M := S.erase u₀
        have hS'_card : S'.card = n := by
          rw [Finset.card_erase_of_mem hu₀, hcard]; omega
        have hr' : r ∉ S' := fun h => hr (Finset.mem_of_mem_erase h)
        -- Restrict `e` to `S' = S \ {u₀}` to obtain a bijection `S' ≃ insert r (S'.erase v)`
        have himg : ∀ u : S', (e ⟨u.1, Finset.mem_of_mem_erase u.2⟩).1 ∈ insert r (S'.erase v) := by
          intro u
          have hmem : (e ⟨u.1, Finset.mem_of_mem_erase u.2⟩).1 ∈ insert r (S.erase u₀) :=
            (e ⟨u.1, Finset.mem_of_mem_erase u.2⟩).2
          have hne_u : (⟨u.1, Finset.mem_of_mem_erase u.2⟩ : S) ≠ ⟨u₀, hu₀⟩ := by
            intro h
            exact (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)
          have hne_v : (e ⟨u.1, Finset.mem_of_mem_erase u.2⟩).1 ≠ v := by
            intro h
            exact hne_u (e.injective (Subtype.ext h))
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne_v, hmem'⟩))
        have hinv_img : ∀ w : (insert r (S'.erase v) : Finset M),
            (e.symm ⟨w.1, by
              rcases Finset.mem_insert.mp w.2 with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase h2))⟩).1 ∈ S' := by
          intro w
          let w' : (insert r (S.erase u₀) : Finset M) := ⟨w.1, by
            rcases Finset.mem_insert.mp w.2 with h1 | h2
            · exact Finset.mem_insert.mpr (Or.inl h1)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase h2))⟩
          have hw_ne_v : w.1 ≠ v := by
            rcases Finset.mem_insert.mp w.2 with h1 | h2
            · rw [h1]; exact Ne.symm hvr
            · exact (Finset.mem_erase.mp h2).1
          have hne_u0 : (e.symm w').1 ≠ u₀ := by
            intro h
            have heq : e.symm w' = ⟨u₀, hu₀⟩ := Subtype.ext h
            have := congrArg e heq
            rw [Equiv.apply_symm_apply] at this
            exact hw_ne_v (congrArg Subtype.val this)
          exact Finset.mem_erase.mpr ⟨hne_u0, (e.symm w').2⟩
        let e' : S' ≃ (insert r (S'.erase v) : Finset M) :=
          { toFun := fun u => ⟨(e ⟨u.1, Finset.mem_of_mem_erase u.2⟩).1, himg u⟩
            invFun := fun w => ⟨(e.symm ⟨w.1, by
              rcases Finset.mem_insert.mp w.2 with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase h2))⟩).1, hinv_img w⟩
            left_inv := fun u => by
              ext; simp
            right_inv := fun w => by
              ext; simp }
        have hih : d.dist v r ≤ ∑ u : S', d.dist u.1 (e' u).1 :=
          sum_dist_ge_of_equiv_replace d n S' hS'_card hv_erase hr' e'
        have hsplit : ∑ u : S, d.dist u.1 (e u).1 =
            d.dist u₀ v + ∑ u : S', d.dist u.1 (e' u).1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u₀, hu₀⟩ : S))]
          congr 1
          refine Finset.sum_bij (fun u _ => (⟨u.1, by
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (by assumption)).1 (Subtype.ext h), u.2⟩⟩ : S'))
            ?_ ?_ ?_ ?_
          · intro u _; exact Finset.mem_univ _
          · intro u₁ _ u₂ _ h; exact Subtype.ext (congrArg (fun z : S' => z.1) h)
          · intro u _
            refine ⟨⟨u.1, Finset.mem_of_mem_erase u.2⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, by ext; rfl⟩
          · intro u _; rfl
        rw [hsplit]
        linarith [d.dist_triangle u₀ v r]

/-- Exact single-swap configuration distance: `D(X, X - x + r) = d(r, x)`. -/
lemma configDist_replace (d : MetricData M) (X : Config M k) {x r : M}
    (hx : x ∈ X.1) (hr : r ∉ X.1) :
    configDist d X (replaceConfig X hx hr) = d.dist r x := by
  let Y := replaceConfig X hx hr
  apply le_antisymm
  · -- Upper bound via the bijection mapping `x ↦ r` and fixing `X \ {x}`
    let e : X.1 ≃ Y.1 :=
      { toFun := fun u =>
          if hu : u.1 = x then ⟨r, Finset.mem_insert_self r _⟩
          else ⟨u.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu, u.2⟩)⟩
        invFun := fun w =>
          if hw : w.1 = r then ⟨x, hx⟩
          else ⟨w.1, Finset.mem_of_mem_erase ((Finset.mem_insert.mp w.2).resolve_left hw)⟩
        left_inv := fun u => by
          dsimp
          by_cases hu : u.1 = x
          · simp only [hu, dite_true]
            exact Subtype.ext hu.symm
          · simp only [hu, dite_false]
            have hne_r : u.1 ≠ r := fun h => hr (h ▸ u.2)
            ext; simp [hne_r]
        right_inv := fun w => by
          dsimp
          by_cases hw : w.1 = r
          · simp only [hw, dite_true]
            exact Subtype.ext hw.symm
          · simp only [hw, dite_false]
            have hmem := (Finset.mem_insert.mp w.2).resolve_left hw
            have hne_x : w.1 ≠ x := (Finset.mem_erase.mp hmem).1
            ext; simp [hne_x] }
    calc configDist d X Y ≤ ∑ u : X.1, d.dist u.1 (e u).1 := configDist_le d X Y e
      _ = d.dist x r := by
          rw [Finset.sum_eq_single (⟨x, hx⟩ : X.1)]
          · simp [e]
          · intro u _ hne
            have hne' : u.1 ≠ x := fun h => hne (Subtype.ext h)
            simp [e, hne', d.dist_self]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = d.dist r x := d.dist_symm x r
  · -- Lower bound via `sum_dist_ge_of_equiv_replace`
    rcases exists_equiv_configDist d X Y with ⟨e, he⟩
    rw [← he, d.dist_symm]
    exact sum_dist_ge_of_equiv_replace d k X.1 X.2 hx hr e

/-- Clique weight `cl(X) = ∑_{i < j} d(x_i, x_j) = (∑_{x ∈ X} ∑_{y ∈ X} d(x, y)) / 2`. -/
noncomputable def cliqueWeight (d : MetricData M) (X : Config M k) : ℝ :=
  (∑ x ∈ X.1, ∑ y ∈ X.1, d.dist x y) / 2

lemma cliqueWeight_nonneg (d : MetricData M) (X : Config M k) : 0 ≤ cliqueWeight d X := by
  unfold cliqueWeight
  have h : 0 ≤ ∑ x ∈ X.1, ∑ y ∈ X.1, d.dist x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => d.dist_nonneg x y
  linarith

/-- For an injective enumeration `x : Fin k → M` of `X`, `∑_{i ≤ j} d(x_i, x_j) = cl(X)`. -/
lemma sum_sym2Idx_dist_eq_cliqueWeight (d : MetricData M) {x : Fin k → M}
    (hx : Function.Injective x) (X : Config M k) (hX : X.1 = Finset.univ.image x) :
    ∑ p : Sym2Idx k, d.dist (x p.1.1) (x p.1.2) = cliqueWeight d X := by
  -- Use `sum_sym2Idx_mul_qprod` with `a = b = fun _ => 1`!
  -- Wait: for `i = j`, `d(x i, x i) = 0`, and for `i < j`, `qprod 1 1 (i, j) = 2`!
  have h2 : (2 : ℝ) * ∑ p : Sym2Idx k, d.dist (x p.1.1) (x p.1.2) =
      ∑ i : Fin k, ∑ j : Fin k, d.dist (x i) (x j) := by
    have hq := sum_sym2Idx_mul_qprod (fun i j => d.dist (x i) (x j))
      (fun i j => d.dist_symm _ _) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    rw [Finset.mul_sum]
    calc ∑ p : Sym2Idx k, 2 * d.dist (x p.1.1) (x p.1.2)
        = ∑ p : Sym2Idx k, d.dist (x p.1.1) (x p.1.2) * qprod (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) p := by
          refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ => ?_
          simp only [qprod]
          split_ifs with h
          · subst h; simp [d.dist_self]
          · ring
      _ = ∑ i : Fin k, ∑ j : Fin k, d.dist (x i) (x j) * (1 * 1) := hq
      _ = ∑ i : Fin k, ∑ j : Fin k, d.dist (x i) (x j) := by simp
  have himg : ∑ u ∈ X.1, ∑ v ∈ X.1, d.dist u v = ∑ i : Fin k, ∑ j : Fin k, d.dist (x i) (x j) := by
    rw [hX, Finset.sum_image (fun i _ j _ h => hx h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => hx h)]
  unfold cliqueWeight
  rw [himg, ← h2]
  ring

end ConfigOps

section WorkFunctionDef

variable {M : Type*} [DecidableEq M] {k : ℕ}

/-- One step of the work function recurrence (`eq:recurrence` of `arXiv:2609.15979`). -/
noncomputable def workStep (hk : 1 ≤ k) (d : MetricData M)
    (w : Config M k → ℝ) (r : M) (X : Config M k) : ℝ :=
  if hr : r ∈ X.1 then w X
  else
    have hne : X.1.Nonempty := Finset.card_pos.mp (by omega)
    X.1.attach.inf' (Finset.attach_nonempty_iff.mpr hne) fun x =>
      w (replaceConfig X x.2 hr) + d.dist r x.1

/-- Work function `w_t(X)` after serving requests `reqs 0, ..., reqs (t - 1)`. -/
noncomputable def workFn (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) : ℕ → Config M k → ℝ
  | 0 => configDist d c0
  | t + 1 => workStep hk d (workFn hk d c0 reqs t) (reqs t)

lemma workStep_of_mem (hk : 1 ≤ k) (d : MetricData M) (w : Config M k → ℝ) {r : M} {X : Config M k}
    (hr : r ∈ X.1) : workStep hk d w r X = w X := by
  simp [workStep, hr]

lemma workStep_le_replace (hk : 1 ≤ k) (d : MetricData M) (w : Config M k → ℝ) {r : M} {X : Config M k}
    (hr : r ∉ X.1) {x : M} (hx : x ∈ X.1) :
    workStep hk d w r X ≤ w (replaceConfig X hx hr) + d.dist r x := by
  simp only [workStep, hr, dite_false]
  exact Finset.inf'_le (fun u : X.1 => w (replaceConfig X u.2 hr) + d.dist r u.1)
    (Finset.mem_attach X.1 ⟨x, hx⟩)

lemma exists_mem_workStep (hk : 1 ≤ k) (d : MetricData M) (w : Config M k → ℝ) {r : M} {X : Config M k}
    (hr : r ∉ X.1) :
    ∃ (x : M) (hx : x ∈ X.1), workStep hk d w r X = w (replaceConfig X hx hr) + d.dist r x := by
  simp only [workStep, hr, dite_false]
  have hne : X.1.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hne)
    (fun u : X.1 => w (replaceConfig X u.2 hr) + d.dist r u.1) with ⟨⟨x, hx⟩, _, heq⟩
  exact ⟨x, hx, heq⟩

/-- One-step 1-Lipschitz preservation: if `w` is 1-Lipschitz w.r.t. `configDist`, so is `workStep w r`. -/
lemma workStep_lipschitz (hk : 1 ≤ k) (d : MetricData M) {w : Config M k → ℝ}
    (hw : ∀ A B, w A ≤ w B + configDist d A B) (r : M) (X Y : Config M k) :
    workStep hk d w r X ≤ workStep hk d w r Y + configDist d X Y := by
  -- First handle the case `r ∈ Y.1`
  have hmemY : ∀ (A B : Config M k), r ∈ B.1 →
      workStep hk d w r A ≤ w B + configDist d A B := by
    intro A B hrB
    by_cases hrA : r ∈ A.1
    · rw [workStep_of_mem hk d w hrA]
      exact hw A B
    · rcases exists_equiv_configDist d B A with ⟨e, he⟩
      let x : M := (e ⟨r, hrB⟩).1
      have hxA : x ∈ A.1 := (e ⟨r, hrB⟩).2
      let A' : Config M k := replaceConfig A hxA hrA
      -- Build bijection `e' : A'.1 ≃ B.1` mapping `r ↦ r` and `u ∈ A \ {x} ↦ e.symm u`
      let e' : A'.1 ≃ B.1 :=
        { toFun := fun u =>
            if hu : u.1 = r then ⟨r, hrB⟩
            else e.symm ⟨u.1, Finset.mem_of_mem_erase ((Finset.mem_insert.mp u.2).resolve_left hu)⟩
          invFun := fun b =>
            if hb : b.1 = r then ⟨r, Finset.mem_insert_self r _⟩
            else
              have hne_x : (e b).1 ≠ x := fun h => hb (congrArg Subtype.val (e.injective (Subtype.ext h)))
              ⟨(e b).1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_x, (e b).2⟩)⟩
          left_inv := fun u => by
            dsimp
            by_cases hu : u.1 = r
            · simp only [hu, dite_true]
              exact Subtype.ext hu.symm
            · simp only [hu, dite_false]
              have hne_r : (e.symm ⟨u.1, Finset.mem_of_mem_erase ((Finset.mem_insert.mp u.2).resolve_left hu)⟩).1 ≠ r := by
                intro h
                have heq : e.symm ⟨u.1, Finset.mem_of_mem_erase ((Finset.mem_insert.mp u.2).resolve_left hu)⟩ = ⟨r, hrB⟩ :=
                  Subtype.ext h
                have := congrArg e heq
                rw [Equiv.apply_symm_apply] at this
                exact (Finset.mem_erase.mp ((Finset.mem_insert.mp u.2).resolve_left hu)).1
                  (congrArg Subtype.val this)
              ext; simp [hne_r]
          right_inv := fun b => by
            dsimp
            by_cases hb : b.1 = r
            · simp only [hb, dite_true]
              exact Subtype.ext hb.symm
            · simp only [hb, dite_false]
              have hne_r : (e b).1 ≠ r := fun h => hrA (h ▸ (e b).2)
              ext; simp [hne_r] }
      have hdist_le : configDist d A' B + d.dist r x ≤ configDist d A B := by
        rw [configDist_symm d A B, ← he]
        calc configDist d A' B + d.dist r x
            ≤ (∑ u : A'.1, d.dist u.1 (e' u).1) + d.dist r x :=
              add_le_add (configDist_le d A' B e') le_rfl
          _ = (∑ b : B.1, d.dist (e'.symm b).1 b.1) + d.dist r x := by
              rw [← Equiv.sum_comp e'.symm]
              congr 1
              refine Finset.sum_congr rfl fun b _ => by simp
          _ = ∑ b : B.1, d.dist b.1 (e b).1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hrB⟩ : B.1))]
              rw [← Finset.add_sum_erase (Finset.univ : Finset B.1)
                (fun b => d.dist b.1 (e b).1) (Finset.mem_univ (⟨r, hrB⟩ : B.1))]
              have h0 : d.dist (e'.symm ⟨r, hrB⟩).1 r = 0 := by simp [e', d.dist_self]
              rw [h0, zero_add, add_comm]
              congr 1
              refine Finset.sum_congr rfl fun b hb => ?_
              have hbr : b.1 ≠ r := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
              simp only [e', Equiv.coe_fn_symm_mk, dite_false, hbr]
              exact d.dist_symm _ _
      have h1 := workStep_le_replace hk d w hrA hxA
      have h2 := hw A' B
      linarith
  by_cases hrY : r ∈ Y.1
  · rw [workStep_of_mem hk d w hrY]
    exact hmemY X Y hrY
  · rcases exists_mem_workStep hk d w hrY with ⟨y, hy, hstepY⟩
    rw [hstepY]
    let Y' := replaceConfig Y hy hrY
    have hrY' : r ∈ Y'.1 := Finset.mem_insert_self r _
    have hDYY' : configDist d Y Y' = d.dist r y := configDist_replace d Y hy hrY
    have h1 := hmemY X Y' hrY'
    have h2 := configDist_triangle d X Y Y'
    linarith

lemma workFn_lipschitz (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k) (reqs : ℕ → M) :
    ∀ t X Y, workFn hk d c0 reqs t X ≤ workFn hk d c0 reqs t Y + configDist d X Y
  | 0, X, Y => by
      simp only [workFn]
      rw [configDist_symm d X Y]
      exact configDist_triangle d c0 Y X
  | t + 1, X, Y => workStep_lipschitz hk d (workFn_lipschitz hk d c0 reqs t) (reqs t) X Y

/-- Work function is monotone nondecreasing in time (`w_{t+1}(X) ≥ w_t(X)`). -/
lemma workFn_mono (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k) (reqs : ℕ → M)
    (t : ℕ) (X : Config M k) :
    workFn hk d c0 reqs t X ≤ workFn hk d c0 reqs (t + 1) X := by
  by_cases hr : reqs t ∈ X.1
  · simp [workFn, workStep_of_mem hk d _ hr]
  · rcases exists_mem_workStep hk d (workFn hk d c0 reqs t) hr with ⟨x, hx, hstep⟩
    change workFn hk d c0 reqs t X ≤ workStep hk d (workFn hk d c0 reqs t) (reqs t) X
    rw [hstep]
    have hlip := workFn_lipschitz hk d c0 reqs t X (replaceConfig X hx hr)
    rwa [configDist_replace d X hx hr] at hlip

/-- Extended cost at step `t`: `ExtCost_t = max_X (w_{t+1}(X) - w_t(X))`. -/
noncomputable def extCost [Fintype M] (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (t : ℕ) : ℝ :=
  (Finset.univ : Finset (Config M k)).sup' ⟨c0, Finset.mem_univ c0⟩
    fun X => workFn hk d c0 reqs (t + 1) X - workFn hk d c0 reqs t X

lemma sub_le_extCost [Fintype M] (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (t : ℕ) (X : Config M k) :
    workFn hk d c0 reqs (t + 1) X - workFn hk d c0 reqs t X ≤ extCost hk d c0 reqs t :=
  Finset.le_sup' (fun Y : Config M k => workFn hk d c0 reqs (t + 1) Y - workFn hk d c0 reqs t Y)
    (Finset.mem_univ X)

lemma exists_config_extCost [Fintype M] (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (t : ℕ) :
    ∃ X : Config M k, workFn hk d c0 reqs (t + 1) X - workFn hk d c0 reqs t X = extCost hk d c0 reqs t := by
  rcases Finset.exists_mem_eq_sup' ⟨c0, Finset.mem_univ c0⟩
    (fun Y : Config M k => workFn hk d c0 reqs (t + 1) Y - workFn hk d c0 reqs t Y) with ⟨X, _, hX⟩
  exact ⟨X, hX.symm⟩

lemma extCost_nonneg [Fintype M] (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (t : ℕ) : 0 ≤ extCost hk d c0 reqs t := by
  have h := workFn_mono hk d c0 reqs t c0
  have hle := sub_le_extCost hk d c0 reqs t c0
  linarith

/-- A WFA trajectory: starts at `c0`, serves each request `reqs t ∈ C (t+1)`, and chooses
`C (t+1)` minimizing `w_{t+1}(Y) + D(C t, Y)` over all `Y ∋ reqs t` (or lazily over
`Y ⊆ C t ∪ {reqs t}`). Both yield the exact WFA transition equation
`w_{t+1}(C (t+1)) + D(C t, C (t+1)) = w_{t+1}(C t)`. -/
structure WfaTrajectory (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k) (reqs : ℕ → M) where
  cfg : ℕ → Config M k
  init : cfg 0 = c0
  serves : ∀ t, reqs t ∈ (cfg (t + 1)).1
  minimizes : ∀ t (Y : Config M k), reqs t ∈ Y.1 →
    workFn hk d c0 reqs (t + 1) (cfg (t + 1)) + configDist d (cfg t) (cfg (t + 1)) ≤
      workFn hk d c0 reqs (t + 1) Y + configDist d (cfg t) Y

lemma WfaTrajectory.step_eq {hk : 1 ≤ k} {d : MetricData M} {c0 : Config M k} {reqs : ℕ → M}
    (W : WfaTrajectory hk d c0 reqs) (t : ℕ) :
    workFn hk d c0 reqs (t + 1) (W.cfg (t + 1)) + configDist d (W.cfg t) (W.cfg (t + 1)) =
      workFn hk d c0 reqs (t + 1) (W.cfg t) := by
  apply le_antisymm
  · by_cases hr : reqs t ∈ (W.cfg t).1
    · calc workFn hk d c0 reqs (t + 1) (W.cfg (t + 1)) + configDist d (W.cfg t) (W.cfg (t + 1))
          ≤ workFn hk d c0 reqs (t + 1) (W.cfg t) + configDist d (W.cfg t) (W.cfg t) :=
            W.minimizes t (W.cfg t) hr
        _ = workFn hk d c0 reqs (t + 1) (W.cfg t) := by rw [configDist_self, add_zero]
    · rcases exists_mem_workStep hk d (workFn hk d c0 reqs t) hr with ⟨x, hx, hstep⟩
      let Y := replaceConfig (W.cfg t) hx hr
      have hrY : reqs t ∈ Y.1 := Finset.mem_insert_self _ _
      calc workFn hk d c0 reqs (t + 1) (W.cfg (t + 1)) + configDist d (W.cfg t) (W.cfg (t + 1))
          ≤ workFn hk d c0 reqs (t + 1) Y + configDist d (W.cfg t) Y := W.minimizes t Y hrY
        _ = workFn hk d c0 reqs t Y + d.dist (reqs t) x := by
            rw [workFn, workStep_of_mem hk d _ hrY, configDist_replace d (W.cfg t) hx hr]
        _ = workFn hk d c0 reqs (t + 1) (W.cfg t) := hstep.symm
  · exact workFn_lipschitz hk d c0 reqs (t + 1) (W.cfg t) (W.cfg (t + 1))

/-- Total movement cost of a WFA trajectory over the first `T` requests. -/
noncomputable def wfaCost {hk : 1 ≤ k} {d : MetricData M} {c0 : Config M k} {reqs : ℕ → M}
    (W : WfaTrajectory hk d c0 reqs) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, configDist d (W.cfg t) (W.cfg (t + 1))

/-- **Lemma `lem:accounting` (Chrobak–Larmore Extended-Cost Accounting, Appendix A of `arXiv:2609.15979`)**:
`WFA(r_1, ..., r_T) + w_T(C_T) ≤ ∑_{t=0}^{T-1} ExtCost_t`. -/
theorem wfa_accounting [Fintype M] {hk : 1 ≤ k} {d : MetricData M} {c0 : Config M k} {reqs : ℕ → M}
    (W : WfaTrajectory hk d c0 reqs) (T : ℕ) :
    wfaCost W T + workFn hk d c0 reqs T (W.cfg T) ≤
      ∑ t ∈ Finset.range T, extCost hk d c0 reqs t := by
  have htele : wfaCost W T + workFn hk d c0 reqs T (W.cfg T) =
      ∑ t ∈ Finset.range T,
        (workFn hk d c0 reqs (t + 1) (W.cfg t) - workFn hk d c0 reqs t (W.cfg t)) := by
    induction T with
    | zero =>
      simp [wfaCost, W.init, workFn, configDist_self]
    | succ T ih =>
      rw [Finset.sum_range_succ, wfaCost, Finset.sum_range_succ]
      have hstep := W.step_eq T
      have hcost : ∑ t ∈ Finset.range T, configDist d (W.cfg t) (W.cfg (t + 1)) = wfaCost W T := rfl
      rw [hcost]
      linarith
  rw [htele]
  exact Finset.sum_le_sum fun t _ => sub_le_extCost hk d c0 reqs t (W.cfg t)

end WorkFunctionDef

end KServer
