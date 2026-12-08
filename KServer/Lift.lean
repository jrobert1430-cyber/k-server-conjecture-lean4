import KServer.ValuedField
import KServer.WorkFunction
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Algebraic Lift of the Work Function (`arXiv:2609.15979`, Section 2.2–2.3)

We formalize:
- `exists_det_one_normalize` (`lem:normalization`): determinant-1 coordinate change sending
  any nonzero vector `v` to `e₁` while staying inside `UsesOnly S`;
- `det_replaceRow0` (`eq:lift-recurrence`): exact algebraic row-0 replacement determinant identity;
- `val_det_replaceRow0` (`lem:lift-update`): preservation of the valuation invariant under a request;
- `AlgebraicState` (`thm:state`): inductively maintained `k × M` matrix state whose maximal minors
  have valuations identically equal to the work function `w_t(X)`.
-/

namespace KServer

open Matrix BigOperators

/-- Formal coefficient variables for a $k$-server instance on `M`:
`Sum.inl (i, x)` represents `γ_{i,x}` (initial matching),
`Sum.inr (t, x)` represents `ξ_{t,x}` (request step `t`). -/
abbrev ServerVar (k : ℕ) (M : Type*) := (Fin k × M) ⊕ (ℕ × M)

/-- Variables introduced strictly before request step `t`. -/
def varsUpTo (k : ℕ) (M : Type*) (t : ℕ) : Set (ServerVar k M) :=
  { v | match v with
        | Sum.inl _ => True
        | Sum.inr (s, _) => s < t }

lemma varsUpTo_mono {k : ℕ} {M : Type*} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    varsUpTo k M t₁ ⊆ varsUpTo k M t₂ := by
  rintro (p | ⟨s, x⟩) hp
  · trivial
  · exact lt_of_lt_of_le hp h

lemma inl_mem_varsUpTo {k : ℕ} {M : Type*} (t : ℕ) (p : Fin k × M) :
    (Sum.inl p : ServerVar k M) ∈ varsUpTo k M t := trivial

lemma inr_notMem_varsUpTo {k : ℕ} {M : Type*} (t : ℕ) (x : M) :
    (Sum.inr (t, x) : ServerVar k M) ∉ varsUpTo k M t :=
  Nat.lt_irrefl t

lemma inr_mem_varsUpTo_succ {k : ℕ} {M : Type*} (t : ℕ) (x : M) :
    (Sum.inr (t, x) : ServerVar k M) ∈ varsUpTo k M (t + 1) :=
  Nat.lt_succ_self t

section Normalization

variable {V : Type*}

/-- Case `v 0 ≠ 0` of `lem:normalization`: explicit lower-triangular determinant-1 matrix
sending `v` to `e_0` with all entries in `UsesOnly S`. -/
private lemma exists_det_one_normalize_of_zero_ne {k : ℕ} (hk : 2 ≤ k) {S : Set V}
    (v : Fin k → ValField V) (hv0 : v ⟨0, by omega⟩ ≠ 0) (hvS : ∀ i, v i ∈ UsesOnly S) :
    ∃ B : Matrix (Fin k) (Fin k) (ValField V),
      B.det = 1 ∧ B *ᵥ v = Pi.single ⟨0, by omega⟩ 1 ∧ ∀ i j, B i j ∈ UsesOnly S := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let B : Matrix (Fin k) (Fin k) (ValField V) := Matrix.of fun i j =>
    if i = i0 then
      if j = i0 then (v i0)⁻¹ else 0
    else if i = i1 then
      if j = i0 then -(v i1) else if j = i1 then v i0 else 0
    else
      if j = i0 then -(v i) * (v i0)⁻¹ else if j = i then 1 else 0
  refine ⟨B, ?_, ?_, ?_⟩
  · -- `B` is lower triangular (`i < j → B i j = 0`), so `det B = ∏ i, B i i = (v i0)⁻¹ * v i0 = 1`
    have htri : B.IsLowerTriangular := by
      intro i j hij
      dsimp only [B, Matrix.of_apply]
      have hj0 : j ≠ i0 := by
        intro h; subst h; exact Nat.not_lt_zero i.1 hij
      have hji : j ≠ i := ne_of_gt hij
      split_ifs <;> simp_all
    rw [Matrix.det_of_isLowerTriangular B htri]
    have hdiag : ∀ i : Fin k, B i i =
        if i = i0 then (v i0)⁻¹ else if i = i1 then v i0 else 1 := by
      intro i
      dsimp only [B, Matrix.of_apply]
      by_cases hi0 : i = i0
      · subst hi0; simp
      · by_cases hi1 : i = i1
        · subst hi1; simp [hi0]
        · simp [hi0, hi1]
    simp_rw [hdiag]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    rw [if_pos rfl]
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin k)).erase i0 :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase _ _ hi1_mem]
    rw [if_neg h01.symm, if_pos rfl]
    have hrest : ∏ i ∈ ((Finset.univ : Finset (Fin k)).erase i0).erase i1,
        (if i = i0 then (v i0)⁻¹ else if i = i1 then v i0 else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hi1' : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi0', hi1']
    rw [hrest, mul_one, inv_mul_cancel₀ hv0]
  · -- `B *ᵥ v = Pi.single i0 1`
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    by_cases hi0 : i = i0
    · subst hi0
      rw [if_pos rfl, Finset.sum_eq_single i0]
      · simp [B]; exact inv_mul_cancel₀ hv0
      · intro j _ hj; simp [B, hj]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    · rw [if_neg hi0]
      by_cases hi1 : i = i1
      · subst hi1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin k)).erase i0 :=
          Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase _ _ hi1_mem]
        have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin k)).erase i0).erase i1, B i1 j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [B, h01.symm, hj0, hj1]
        rw [hrest, add_zero]
        have hBi10 : B i1 i0 = -(v i1) := by simp [B, h01.symm]
        have hBi11 : B i1 i1 = v i0 := by simp [B, h01.symm]
        rw [hBi10, hBi11]; ring
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi_mem : i ∈ (Finset.univ : Finset (Fin k)).erase i0 :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hi_mem]
        have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin k)).erase i0).erase i, B i j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [B, hi0, hi1, hj0, hji]
        rw [hrest, add_zero]
        have hBi0 : B i i0 = -(v i) * (v i0)⁻¹ := by simp [B, hi0, hi1]
        have hBii : B i i = 1 := by simp [B, hi0, hi1]
        rw [hBi0, hBii, mul_assoc, inv_mul_cancel₀ hv0, mul_one, one_mul, neg_add_cancel]
  · -- All entries lie in `UsesOnly S`
    intro i j
    dsimp only [B, Matrix.of_apply]
    split_ifs
    · exact inv_mem (hvS i0)
    · exact zero_mem _
    · exact neg_mem (hvS i1)
    · exact hvS i0
    · exact zero_mem _
    · exact mul_mem (neg_mem (hvS i)) (inv_mem (hvS i0))
    · exact one_mem _
    · exact zero_mem _

/-- **Lemma `lem:normalization` (`arXiv:2609.15979`)**:
For `k ≥ 2` and any nonzero `v ∈ (ValField V)^k` whose entries lie in `UsesOnly S`,
there exists `B` with `det B = 1`, `B *ᵥ v = e_0`, and all entries of `B` in `UsesOnly S`. -/
theorem exists_det_one_normalize {k : ℕ} (hk : 2 ≤ k) {S : Set V}
    (v : Fin k → ValField V) (hv : v ≠ 0) (hvS : ∀ i, v i ∈ UsesOnly S) :
    ∃ B : Matrix (Fin k) (Fin k) (ValField V),
      B.det = 1 ∧ B *ᵥ v = Pi.single ⟨0, by omega⟩ 1 ∧ ∀ i j, B i j ∈ UsesOnly S := by
  let i0 : Fin k := ⟨0, by omega⟩
  by_cases hv0 : v i0 ≠ 0
  · exact exists_det_one_normalize_of_zero_ne hk v hv0 hvS
  · -- Pick `p` with `v p ≠ 0`; then `p ≠ i0`
    have hex : ∃ p : Fin k, v p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨p, hvp⟩
    have hpi0 : p ≠ i0 := fun h => hv0 (h ▸ hvp)
    -- Signed swap matrix `P` swapping `i0` and `p` and negating row `p` (`det P = 1`)
    let σ : Equiv.Perm (Fin k) := Equiv.swap i0 p
    let D : Fin k → ValField V := fun i => if i = p then -1 else 1
    let P : Matrix (Fin k) (Fin k) (ValField V) :=
      Matrix.diagonal D * (1 : Matrix (Fin k) (Fin k) (ValField V)).submatrix σ id
    have hP_det : P.det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one]
      have hD : ∏ i : Fin k, D i = -1 := by
        rw [Finset.prod_eq_single p]
        · simp [D]
        · intro i _ hip; simp [D, hip]
        · intro h; exact (h (Finset.mem_univ p)).elim
      rw [hD, Equiv.Perm.sign_swap hpi0.symm]
      simp
    have hPv : ∀ i, (P *ᵥ v) i = D i * v (σ i) := by
      intro i
      simp only [P, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro j _ hj
        have h0 : (∑ x : Fin k, (if i = x then D i else 0) * if σ x = j then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hix : i = x
          · subst hix; simp [Ne.symm hj]
          · simp [hix]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ (σ i))).elim
    have hPv0 : (P *ᵥ v) i0 ≠ 0 := by
      rw [hPv i0]
      simp only [D, if_neg hpi0.symm, one_mul, σ, Equiv.swap_apply_left]
      exact hvp
    have hP_mem : ∀ i j, P i j ∈ UsesOnly S := by
      intro i j
      simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      refine sum_mem fun x _ => mul_mem ?_ ?_
      · dsimp only [D]; split_ifs
        · exact neg_mem (one_mem _)
        · exact one_mem _
        · exact zero_mem _
      · split_ifs
        · exact one_mem _
        · exact zero_mem _
    have hPvS : ∀ i, (P *ᵥ v) i ∈ UsesOnly S := by
      intro i
      rw [hPv i]
      refine mul_mem ?_ (hvS (σ i))
      dsimp only [D]; split_ifs
      · exact neg_mem (one_mem _)
      · exact one_mem _
    rcases exists_det_one_normalize_of_zero_ne hk (P *ᵥ v) hPv0 hPvS with ⟨B₁, hB₁_det, hB₁_vec, hB₁_S⟩
    refine ⟨B₁ * P, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, hB₁_det, hP_det, mul_one]
    · rw [← Matrix.mulVec_mulVec, hB₁_vec]
    · intro i j
      rw [Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (hB₁_S i l) (hP_mem l j)

end Normalization

section RowReplacement

variable {V M : Type*} [DecidableEq M]

/-- Replace row `0` of `Q : Matrix (Fin k) M (ValField V)` by `δ : M → ValField V`. -/
def replaceRow0 {k : ℕ} (hk : 1 ≤ k) (Q : Matrix (Fin k) M (ValField V))
    (δ : M → ValField V) : Matrix (Fin k) M (ValField V) :=
  Matrix.of fun i x => if i = ⟨0, by omega⟩ then δ x else Q i x

/-- **Exact algebraic recurrence (`eq:lift-recurrence` of `arXiv:2609.15979`)**:
If `Q.col r = e_0`, then replacing row `0` by `δ` gives
`det(q'_{x_1}, ..., q'_{x_k}) = ∑_j δ(x_j) * det(q_{x_1}, ..., q_r, ..., q_{x_k})`. -/
theorem det_replaceRow0 {k : ℕ} (hk : 1 ≤ k) (Q : Matrix (Fin k) M (ValField V))
    (δ : M → ValField V) (r : M) (hQr : Q.col r = Pi.single ⟨0, by omega⟩ 1) (x : Fin k → M) :
    ((replaceRow0 hk Q δ).submatrix id x).det =
      ∑ j : Fin k, δ (x j) * (Q.submatrix id (Function.update x j r)).det := by
  let i0 : Fin k := ⟨0, by omega⟩
  let Mmat := (replaceRow0 hk Q δ).submatrix id x
  -- Rewrite LHS by partitioning permutations `σ` according to `j = σ.symm i0` (i.e. `σ j = i0`)
  rw [Matrix.det_apply]
  have hpart : ∑ σ : Equiv.Perm (Fin k),
      Equiv.Perm.sign σ • ∏ l : Fin k, Mmat (σ l) l =
      ∑ j : Fin k, ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => σ.symm i0 = j),
        Equiv.Perm.sign σ • ∏ l : Fin k, Mmat (σ l) l := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  -- On RHS, every permutation σ with `σ.symm i0 ≠ j` (i.e. `σ j ≠ i0`) vanishes because col j is e_0
  have hfilter : ∑ σ : Equiv.Perm (Fin k),
      δ (x j) * (Equiv.Perm.sign σ • ∏ l : Fin k, (Q.submatrix id (Function.update x j r)) (σ l) l) =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => σ.symm i0 = j),
        δ (x j) * (Equiv.Perm.sign σ • ∏ l : Fin k, (Q.submatrix id (Function.update x j r)) (σ l) l) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro σ _ hnot
    have hne : σ j ≠ i0 := by
      intro heq
      apply hnot
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ σ, (Equiv.symm_apply_eq σ).mpr heq.symm⟩
    have hcolj : (Q.submatrix id (Function.update x j r)) (σ j) j = 0 := by
      simp only [Matrix.submatrix_apply, id_eq, Function.update_self]
      have h := congrFun hQr (σ j)
      simpa [Matrix.col, Pi.single_apply, i0, hne] using h
    have hprod0 : ∏ l : Fin k, (Q.submatrix id (Function.update x j r)) (σ l) l = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hcolj
    rw [hprod0, Units.smul_def, zsmul_eq_mul, mul_zero, mul_zero]
  rw [hfilter]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσj : σ j = i0 := ((Equiv.symm_apply_eq σ).mp (Finset.mem_filter.mp hσ).2).symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun l => (Q.submatrix id (Function.update x j r)) (σ l) l) (Finset.mem_univ j)]
  have hM_j : Mmat (σ j) j = δ (x j) := by
    simp [Mmat, replaceRow0, hσj, i0]
  have hN_j : (Q.submatrix id (Function.update x j r)) (σ j) j = 1 := by
    simp only [Matrix.submatrix_apply, id_eq, Function.update_self, hσj]
    have h := congrFun hQr i0
    simpa [Matrix.col, i0] using h
  have hrest : ∏ l ∈ Finset.univ.erase j, Mmat (σ l) l =
      ∏ l ∈ Finset.univ.erase j, (Q.submatrix id (Function.update x j r)) (σ l) l := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hσl : σ l ≠ i0 := by
      intro heq
      exact hlj (σ.injective (heq.trans hσj.symm))
    simp [Mmat, replaceRow0, hσl, hlj, i0]
  rw [hM_j, hN_j, one_mul, hrest]
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

/-- Helper: replacing `x j` by `r` in an injective map `x : Fin k → M` when `r ∉ image x`
yields an injective map whose image is `replaceConfig X (x j) r`. -/
lemma injective_update_of_notMem {k : ℕ} {x : Fin k → M} (hx : Function.Injective x)
    {r : M} (hr : r ∉ Finset.univ.image x) (j : Fin k) :
    Function.Injective (Function.update x j r) := by
  intro a b hab
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · subst ha
    simp only [Function.update_self, Function.update_of_ne hb] at hab
    exfalso; exact hr (hab ▸ Finset.mem_image_of_mem x (Finset.mem_univ b))
  · subst hb
    simp only [Function.update_self, Function.update_of_ne ha] at hab
    exfalso; exact hr (hab.symm ▸ Finset.mem_image_of_mem x (Finset.mem_univ a))
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hx hab

lemma image_update_eq_replace {k : ℕ} {x : Fin k → M} (hx : Function.Injective x)
    {r : M} (hr : r ∉ Finset.univ.image x) (j : Fin k) :
    Finset.univ.image (Function.update x j r) =
      insert r ((Finset.univ.image x).erase (x j)) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = j
    · subst ha; left; simp
    · right
      rw [Function.update_of_ne ha]
      exact ⟨fun h => ha (hx h), ⟨a, rfl⟩⟩
  · rintro (rfl | ⟨hne, a, rfl⟩)
    · exact ⟨j, by simp⟩
    · have haj : a ≠ j := fun h => hne (congrArg x h)
      exact ⟨a, Function.update_of_ne haj r x⟩

/-- **Lemma `lem:lift-update` (`arXiv:2609.15979`)**:
If `Q` represents work function `w` and uses only variables in `S`, and `Q.col r = e_0`,
then replacing row `0` by `δ_r = 1`, `δ_x = ξ_x z^{d(r,x)}` (with fresh `ξ_x ∉ S`)
produces `Q'` representing `workStep w r`. -/
theorem val_det_replaceRow0 {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (w : Config M k → ℝ) (r : M) {S : Set V}
    (Q : Matrix (Fin k) M (ValField V))
    (hQ_S : ∀ i x, Q i x ∈ UsesOnly S)
    (hQr : Q.col r = Pi.single ⟨0, by omega⟩ 1)
    (hQ_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (Q.submatrix id x).det =
        (w ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ))
    (ξ : M → V) (hξ_inj : Function.Injective ξ) (hξ_fresh : ∀ x, ξ x ∉ S)
    (x : Fin k → M) (hx : Function.Injective x) :
    let δ : M → ValField V := fun y => if y = r then 1 else var (ξ y) * zpow (d.dist r y)
    val ((replaceRow0 hk Q δ).submatrix id x).det =
      (workStep hk d w r
        ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ) := by
  intro δ
  let X : Config M k := ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩
  rw [det_replaceRow0 hk Q δ r hQr x]
  by_cases hr : r ∈ X.1
  · -- Case `r ∈ X`: pick `j₀` with `x j₀ = r`; all `j ≠ j₀` have two copies of col `r` so det = 0
    rcases Finset.mem_image.mp hr with ⟨j₀, _, hj₀⟩
    have hsum : ∑ j : Fin k, δ (x j) * (Q.submatrix id (Function.update x j r)).det =
        (Q.submatrix id x).det := by
      rw [Finset.sum_eq_single j₀]
      · have hupd : Function.update x j₀ r = x := by
          ext l; by_cases h : l = j₀ <;> simp [h, hj₀]
        simp [δ, hj₀, hupd]
      · intro j _ hjj0
        have hdup : (Q.submatrix id (Function.update x j r)).det = 0 := by
          apply Matrix.det_zero_of_column_eq hjj0
          intro i
          simp [Function.update_of_ne (Ne.symm hjj0), hj₀]
        rw [hdup, mul_zero]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hsum, hQ_val x hx, workStep_of_mem hk d w hr]
  · -- Case `r ∉ X`: apply `val_sum_fresh` (`lem:fresh`)!
    have hterm : ∀ j : Fin k,
        δ (x j) * (Q.submatrix id (Function.update x j r)).det =
          var (ξ (x j)) * zpow (d.dist r (x j)) * (Q.submatrix id (Function.update x j r)).det := by
      intro j
      have hne : x j ≠ r := fun h => hr (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ j))
      simp [δ, hne]
    simp_rw [hterm]
    have hdet_S : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        (Q.submatrix id (Function.update x j r)).det ∈ UsesOnly S := by
      intro j _
      rw [Matrix.det_apply]
      refine sum_mem fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      refine mul_mem ?_ (prod_mem fun l _ => hQ_S _ _)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, neg_mem, one_mem]
    rw [val_sum_fresh Finset.univ (fun j => ξ (x j))
      (fun a _ b _ h => hx (hξ_inj h))
      (fun j _ => hξ_fresh (x j))
      (fun j => d.dist r (x j))
      (fun j => (Q.submatrix id (Function.update x j r)).det)
      hdet_S]
    -- Match each infimum term with `w (replaceConfig X (x j) r) + d(r, x j)`
    have hval_each : ∀ j : Fin k,
        ((d.dist r (x j) : WithTop ℝ) + val (Q.submatrix id (Function.update x j r)).det) =
          ((w (replaceConfig X (Finset.mem_image_of_mem x (Finset.mem_univ j)) hr) +
              d.dist r (x j) : ℝ) : WithTop ℝ) := by
      intro j
      have hinj := injective_update_of_notMem hx hr j
      rw [hQ_val (Function.update x j r) hinj]
      have hcfg : (⟨Finset.univ.image (Function.update x j r),
            by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩ : Config M k) =
          replaceConfig X (Finset.mem_image_of_mem x (Finset.mem_univ j)) hr :=
        Subtype.ext (image_update_eq_replace hx hr j)
      rw [hcfg]
      norm_cast
      ring
    simp_rw [hval_each]
    -- Convert `Finset.inf` over `Fin k` in `WithTop ℝ` to `workStep` (`Finset.inf'` over `X.1.attach`)
    change _ = (workStep hk d w r X : WithTop ℝ)
    simp only [workStep, hr, dite_false]
    have hne_X : X.1.Nonempty := Finset.card_pos.mp (by rw [X.2]; omega)
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hne_X)
        (fun u : X.1 => w (replaceConfig X u.2 hr) + d.dist r u.1) with ⟨⟨u, hu⟩, _, heq⟩
      rw [heq]
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      exact Finset.inf_le (Finset.mem_univ j)
    · rw [Finset.le_inf_iff]
      intro j _
      exact WithTop.coe_le_coe.mpr
        (Finset.inf'_le (fun u : X.1 => w (replaceConfig X u.2 hr) + d.dist r u.1)
          (Finset.mem_attach X.1 ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩))

end RowReplacement

section AlgebraicState

variable {M : Type*} [DecidableEq M]

/-- An algebraic matrix state at time `t` representing `workFn t` (`thm:state`). -/
structure LiftState {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (t : ℕ) where
  mat : Matrix (Fin k) M (ValField (ServerVar k M))
  usesOnly : ∀ i x, mat i x ∈ UsesOnly (varsUpTo k M t)
  det_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
    val (mat.submatrix id x).det =
      (workFn hk d c0 reqs t
        ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ)

/-- Every configuration `X : Config M k` admits an injective enumeration `Fin k → M`. -/
lemma exists_enum_config {k : ℕ} (X : Config M k) :
    ∃ x : Fin k → M, Function.Injective x ∧ X.1 = Finset.univ.image x := by
  have hcard : Fintype.card (Fin k) = Fintype.card X.1 := by simp [X.2]
  let e : Fin k ≃ X.1 := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h), ?_⟩
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hm; exact ⟨e.symm ⟨m, hm⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (e i).2

/-- Initial algebraic state at `t = 0` (`eq:initial-columns` & `eq:initial-lift`). -/
noncomputable def initLiftState {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (s : Fin k → M) (hs_inj : Function.Injective s)
    (hs_img : c0.1 = Finset.univ.image s) :
    LiftState hk d c0 reqs 0 where
  mat := Matrix.of fun i x => var (Sum.inl (i, x)) * zpow (d.dist (s i) x)
  usesOnly := fun i x =>
    mul_mem (var_mem_usesOnly (inl_mem_varsUpTo 0 (i, x))) (zpow_mem_usesOnly _ _)
  det_val := fun x hx => by
    have hsub : (Matrix.of fun i y =>
        var (Sum.inl (i, y) : ServerVar k M) * zpow (d.dist (s i) y)).submatrix id x =
        Matrix.of fun i j => var (Sum.inl (i, x j)) * zpow (d.dist (s i) (x j)) := rfl
    rw [hsub, val_initial_det d.dist s x hx Sum.inl Sum.inl_injective]
    let X : Config M k := ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩
    change Finset.univ.inf (fun σ : Equiv.Perm (Fin k) =>
        ((∑ i : Fin k, d.dist (s i) (x (σ i)) : ℝ) : WithTop ℝ)) =
      (configDist d c0 X : WithTop ℝ)
    rw [configDist_of_inj d hs_inj hx c0 X hs_img rfl]
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm (Fin k))).Nonempty)
        (fun σ : Equiv.Perm (Fin k) => ∑ i : Fin k, d.dist (s i) (x (σ i))) with ⟨σ₀, _, hσ₀⟩
      rw [hσ₀]
      exact Finset.inf_le (Finset.mem_univ σ₀)
    · rw [Finset.le_inf_iff]
      intro σ _
      exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ (Finset.mem_univ σ))

/-- Every column of a `LiftState` is nonzero (since every `r ∈ M` belongs to some configuration). -/
lemma LiftState.col_ne_zero {k : ℕ} {hk : 1 ≤ k} {d : MetricData M} {c0 : Config M k}
    {reqs : ℕ → M} {t : ℕ} (st : LiftState hk d c0 reqs t) (r : M) :
    st.mat.col r ≠ 0 := by
  -- Find a configuration `X` containing `r`
  have hex_cfg : ∃ X : Config M k, r ∈ X.1 := by
    by_cases hr : r ∈ c0.1
    · exact ⟨c0, hr⟩
    · have hne : c0.1.Nonempty := Finset.card_pos.mp (by rw [c0.2]; omega)
      rcases hne with ⟨u, hu⟩
      exact ⟨replaceConfig c0 hu hr, Finset.mem_insert_self r _⟩
  rcases hex_cfg with ⟨X, hrX⟩
  rcases exists_enum_config X with ⟨x, hx_inj, hx_img⟩
  rw [hx_img] at hrX
  rcases Finset.mem_image.mp hrX with ⟨j₀, _, hj₀⟩
  intro hcol0
  have hdet0 : (st.mat.submatrix id x).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j₀
    intro i
    simp only [Matrix.submatrix_apply, id_eq, hj₀]
    exact congrFun hcol0 i
  have hval := st.det_val x hx_inj
  rw [hdet0, val_zero] at hval
  exact WithTop.top_ne_coe hval

/-- One normalized algebraic transition from `st` (at time `t`) to `next` (at time `t + 1`). -/
structure LiftStep {k : ℕ} {hk : 1 ≤ k} {d : MetricData M} {c0 : Config M k}
    {reqs : ℕ → M} {t : ℕ} (st : LiftState hk d c0 reqs t) where
  B : Matrix (Fin k) (Fin k) (ValField (ServerVar k M))
  B_det : B.det = 1
  normMat : Matrix (Fin k) M (ValField (ServerVar k M))
  normMat_eq : normMat = B * st.mat
  normMat_col_r : normMat.col (reqs t) = Pi.single ⟨0, by omega⟩ 1
  δ : M → ValField (ServerVar k M)
  δ_eq : δ = fun y => if y = reqs t then 1 else var (Sum.inr (t, y)) * zpow (d.dist (reqs t) y)
  next : LiftState hk d c0 reqs (t + 1)
  next_mat_eq : next.mat = replaceRow0 hk normMat δ

/-- Construct a `LiftStep` from any `LiftState` at time `t` (for `k ≥ 2`). -/
noncomputable def mkLiftStep {k : ℕ} (hk2 : 2 ≤ k) {d : MetricData M} {c0 : Config M k}
    {reqs : ℕ → M} {t : ℕ} (st : LiftState (by omega : 1 ≤ k) d c0 reqs t) :
    LiftStep st := by
  have hk1 : 1 ≤ k := by omega
  let r := reqs t
  have hne : st.mat.col r ≠ 0 := st.col_ne_zero r
  have hvS : ∀ i, st.mat.col r i ∈ UsesOnly (varsUpTo k M t) := fun i => st.usesOnly i r
  let hB := exists_det_one_normalize hk2 (st.mat.col r) hne hvS
  let B := Classical.choose hB
  have hB_spec := Classical.choose_spec hB
  have hB_det : B.det = 1 := hB_spec.1
  have hB_vec : B *ᵥ st.mat.col r = Pi.single ⟨0, by omega⟩ 1 := hB_spec.2.1
  have hB_S : ∀ i j, B i j ∈ UsesOnly (varsUpTo k M t) := hB_spec.2.2
  let Qnorm := B * st.mat
  have hQnorm_col : Qnorm.col r = Pi.single ⟨0, by omega⟩ 1 := by
    funext i
    have h1 : Qnorm.col r i = (B *ᵥ st.mat.col r) i := by
      simp [Qnorm, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col]
    rw [h1, hB_vec]
  have hQnorm_S : ∀ i x, Qnorm i x ∈ UsesOnly (varsUpTo k M t) := by
    intro i x
    change (B * st.mat) i x ∈ UsesOnly (varsUpTo k M t)
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (hB_S i l) (st.usesOnly l x)
  have hQnorm_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (Qnorm.submatrix id x).det =
        (workFn hk1 d c0 reqs t
          ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ) := by
    intro x hx
    have hsub : Qnorm.submatrix id x = B * st.mat.submatrix id x := by
      ext i j; simp [Qnorm, Matrix.mul_apply]
    rw [hsub, Matrix.det_mul, hB_det, one_mul]
    exact st.det_val x hx
  let δ : M → ValField (ServerVar k M) :=
    fun y => if y = r then 1 else var (Sum.inr (t, y)) * zpow (d.dist r y)
  let Qnext := replaceRow0 hk1 Qnorm δ
  have hQnext_S : ∀ i x, Qnext i x ∈ UsesOnly (varsUpTo k M (t + 1)) := by
    intro i x
    dsimp only [Qnext, replaceRow0, Matrix.of_apply]
    split_ifs with hi
    · dsimp only [δ]
      split_ifs
      · exact one_mem _
      · exact mul_mem (var_mem_usesOnly (inr_mem_varsUpTo_succ t x)) (zpow_mem_usesOnly _ _)
    · exact usesOnly_mono (varsUpTo_mono (Nat.le_succ t)) (hQnorm_S i x)
  have hQnext_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (Qnext.submatrix id x).det =
        (workFn hk1 d c0 reqs (t + 1)
          ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ) := by
    intro x hx
    exact val_det_replaceRow0 hk1 d (workFn hk1 d c0 reqs t) r Qnorm hQnorm_S hQnorm_col hQnorm_val
      (fun y => Sum.inr (t, y))
      (fun a b h => by injection h with h'; exact congrArg Prod.snd h')
      (fun y => inr_notMem_varsUpTo t y) x hx
  exact
    { B := B
      B_det := hB_det
      normMat := Qnorm
      normMat_eq := rfl
      normMat_col_r := hQnorm_col
      δ := δ
      δ_eq := rfl
      next := ⟨Qnext, hQnext_S, hQnext_val⟩
      next_mat_eq := rfl }

/-- **Theorem `thm:state` (`arXiv:2609.15979`)**:
Inductively maintained sequence of algebraic matrix states `liftSeq t` for all times `t : ℕ`. -/
noncomputable def liftSeq {k : ℕ} (hk2 : 2 ≤ k) (d : MetricData M) (c0 : Config M k)
    (reqs : ℕ → M) (s : Fin k → M) (hs_inj : Function.Injective s)
    (hs_img : c0.1 = Finset.univ.image s) :
    (t : ℕ) → LiftState (by omega : 1 ≤ k) d c0 reqs t
  | 0 => initLiftState (by omega) d c0 reqs s hs_inj hs_img
  | t + 1 => (mkLiftStep hk2 (liftSeq hk2 d c0 reqs s hs_inj hs_img t)).next

end AlgebraicState

end KServer

