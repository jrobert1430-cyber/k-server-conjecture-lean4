import KServer.SymSquare
import KServer.MinorVal
import KServer.Lift

/-!
# The Quadratic Potential, Identities A & B, and the $k$-Server Conjecture (`arXiv:2609.15979`, Sections 4–5)

We formalize:
- `QMat` and the potential `Psi = mu (QMat Q)` (`eq:Q-definition`);
- `potential_mul_left_det_one`: invariance of `Psi` under determinant-1 basis changes;
- `old_potential_le` (`lem:old-potential`): `Psi ≤ mu Q_hat + mu H`;
- `new_potential_ge` (`lem:new-potential`): `mu Q_hat + mu H_hat ≤ Psi'`;
- `new_potential_eq` (**Identity B**, strictly sharpening `lem:new-potential`): `Psi' = mu Q_hat + mu H_hat`;
- `extended_cost_le` (`lem:extended-cost`): `(w'(X) - w(X)) + mu H ≤ mu H_hat`;
- `extended_cost_eq` (**Identity A**, strictly sharpening `lem:extended-cost`): `extCost + mu H = mu H_hat`;
- `terminal_bound` (`lem:terminal-bound`): `Psi ≤ (k + 1) * w(X) - cl(X)`;
- `initial_potential_eq` (`lem:initial-bound`): `Psi_0 = -cl(c0)`;
- `extended_cost_theorem` (`thm:finite`, eq. `eq:finite-E`);
- `k_server_conjecture` (`thm:main` & `eq:finite-WFA`): for every `k ≥ 1`, every finite pseudometric
  space `(M, d)`, every initial configuration `c0`, every request sequence `reqs`, every WFA
  trajectory `W`, and every offline optimal configuration `X_T`,
  `WFA(r_1, ..., r_T) ≤ k * w_T(X_T) + cl(c0)`.
-/

namespace KServer

open Matrix BigOperators

private lemma coe_sum_withTop {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : WithTop ℝ)) = ((∑ i ∈ s, f i : ℝ) : WithTop ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, WithTop.coe_add]

private lemma det_updateCol_sum_vec {n ι R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (j : n) (s : Finset ι) (u : ι → n → R) :
    (A.updateCol j (fun i => ∑ l ∈ s, u l i)).det = ∑ l ∈ s, (A.updateCol j (u l)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp)
  | insert a s ha ih =>
    have hfn : (fun i => ∑ l ∈ insert a s, u l i) = u a + (fun i => ∑ l ∈ s, u l i) := by
      funext i; exact Finset.sum_insert ha
    rw [hfn, Matrix.det_updateCol_add, Finset.sum_insert ha, ih]

section PotentialDefs

variable {V M : Type*} [Fintype M] [DecidableEq M]

/-- The quadratic matrix `𝒬 = [z^{-d(x,y)} q_x q_y]_{(x,y) ∈ M × M}` (`eq:Q-definition`).
Indexing columns by all pairs `M × M` preserves `mu` since `(x, y)` and `(y, x)` give identical columns. -/
noncomputable def QMat {k : ℕ} (d : MetricData M)
    (Q : Matrix (Fin k) M (ValField V)) : Matrix (Sym2Idx k) (M × M) (ValField V) :=
  Matrix.of fun p xy => zpow (-d.dist xy.1 xy.2) * qprod (Q.col xy.1) (Q.col xy.2) p

/-- The potential `Ψ(Q) = μ(𝒬)` (`eq:Q-definition`). -/
noncomputable def potential {k : ℕ} (d : MetricData M)
    (Q : Matrix (Fin k) M (ValField V)) : WithTop ℝ :=
  mu (QMat d Q)

/-- Left multiplication of `Q` by `B` multiplies `QMat d Q` on the left by `sym2Map B`. -/
lemma QMat_mul_left {k : ℕ} (d : MetricData M)
    (B : Matrix (Fin k) (Fin k) (ValField V)) (Q : Matrix (Fin k) M (ValField V)) :
    QMat d (B * Q) = sym2Map B * QMat d Q := by
  apply Matrix.ext
  rintro p ⟨x, y⟩
  simp only [QMat, Matrix.of_apply, Matrix.mul_apply]
  have hcol : ∀ u : M, (B * Q).col u = B *ᵥ Q.col u := by
    intro u; funext i; simp [Matrix.col, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol x, hcol y, ← sym2Map_mulVec_qprod]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Basis changes with `det B = 1` preserve the potential `Ψ`. -/
lemma potential_mul_left_det_one {k : ℕ} (d : MetricData M)
    (B : Matrix (Fin k) (Fin k) (ValField V)) (hB : B.det = 1)
    (Q : Matrix (Fin k) M (ValField V)) :
    potential d (B * Q) = potential d Q := by
  unfold potential
  rw [QMat_mul_left, mu_mul_left, det_sym2Map, hB, one_pow, val_one, zero_add]

/-- Tail coordinates `{1, ..., k - 1}` of `Fin k`. -/
abbrev TailIdx (k : ℕ) (hk : 1 ≤ k) := { i : Fin k // i ≠ ⟨0, by omega⟩ }

/-- Bottom quadratic coordinates `(i, j)` with `1 ≤ i ≤ j` (i.e. `i ≠ 0`). -/
abbrev BotSym2Idx (k : ℕ) (hk : 1 ≤ k) := { p : Sym2Idx k // p.1.1 ≠ ⟨0, by omega⟩ }

lemma botSym2Idx_snd_ne_zero {k : ℕ} {hk : 1 ≤ k} (p : BotSym2Idx k hk) :
    p.1.1.2 ≠ ⟨0, by omega⟩ := by
  intro h
  have hle : p.1.1.1 ≤ ⟨0, by omega⟩ := h ▸ p.1.2
  have h0 : p.1.1.1.val = 0 := Nat.le_zero.mp hle
  exact p.2 (Fin.ext h0)

/-- Distance-weighted columns `H = [z^{-d(r, x)} q_x]_{x ∈ M}` (`eq:H`). -/
noncomputable def HMat {k : ℕ} (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) : Matrix (Fin k) M (ValField V) :=
  Matrix.of fun i x => zpow (-d.dist r x) * Q i x

/-- Projected distance-weighted columns `Ĥ = [π h_x]_{x ∈ M}` (`eq:H`). -/
noncomputable def HHatMat {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) : Matrix (TailIdx k hk) M (ValField V) :=
  Matrix.of fun i x => zpow (-d.dist r x) * Q i.1 x

/-- Bottom quadratic block `𝒬̂` (`eq:A`), rows `e_i e_j` with `1 ≤ i ≤ j`. -/
noncomputable def QHatMat {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (Q : Matrix (Fin k) M (ValField V)) : Matrix (BotSym2Idx k hk) (M × M) (ValField V) :=
  Matrix.of fun p xy => QMat d Q p.1 xy

/-- Two-block row equivalence `Fin k ⊕ BotSym2Idx k hk ≃ Sym2Idx k`. -/
def equivTopBot {k : ℕ} (hk : 1 ≤ k) : Fin k ⊕ BotSym2Idx k hk ≃ Sym2Idx k where
  toFun
    | Sum.inl j => ⟨(⟨0, by omega⟩, j), Nat.zero_le j.1⟩
    | Sum.inr p => p.1
  invFun p :=
    if h : p.1.1 = ⟨0, by omega⟩ then Sum.inl p.1.2
    else Sum.inr ⟨p, h⟩
  left_inv
    | Sum.inl j => by simp
    | Sum.inr ⟨p, hp⟩ => by simp [hp]
  right_inv := fun ⟨⟨i, j⟩, hij⟩ => by
    dsimp
    by_cases h : i = ⟨0, by omega⟩
    · simp only [h, dite_true]
    · simp only [h, dite_false]

/-- Three-block row equivalence `(Unit ⊕ TailIdx k hk) ⊕ BotSym2Idx k hk ≃ Sym2Idx k`. -/
def equivThree {k : ℕ} (hk : 1 ≤ k) :
    (Unit ⊕ TailIdx k hk) ⊕ BotSym2Idx k hk ≃ Sym2Idx k where
  toFun
    | Sum.inl (Sum.inl ()) => ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩
    | Sum.inl (Sum.inr j) => ⟨(⟨0, by omega⟩, j.1), Nat.zero_le j.1⟩
    | Sum.inr p => p.1
  invFun p :=
    if h1 : p.1.1 = ⟨0, by omega⟩ then
      if h2 : p.1.2 = ⟨0, by omega⟩ then Sum.inl (Sum.inl ())
      else Sum.inl (Sum.inr ⟨p.1.2, h2⟩)
    else Sum.inr ⟨p, h1⟩
  left_inv
    | Sum.inl (Sum.inl ()) => by simp
    | Sum.inl (Sum.inr ⟨j, hj⟩) => by simp [hj]
    | Sum.inr ⟨p, hp⟩ => by simp [hp]
  right_inv := fun ⟨⟨i, j⟩, hij⟩ => by
    dsimp
    by_cases h1 : i = ⟨0, by omega⟩
    · by_cases h2 : j = ⟨0, by omega⟩
      · simp only [h1, h2, dite_true]
      · simp only [h1, h2, dite_true, dite_false]
    · simp only [h1, dite_false]

/-- Equivalence `Unit ⊕ TailIdx k hk ≃ Fin k` separating row `0` from tail rows. -/
def equivHeadTail {k : ℕ} (hk : 1 ≤ k) : Unit ⊕ TailIdx k hk ≃ Fin k where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr j => j.1
  invFun i :=
    if h : i = ⟨0, by omega⟩ then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨j, hj⟩ => by simp [hj]
  right_inv i := by
    dsimp
    by_cases h : i = ⟨0, by omega⟩
    · simp only [h, dite_true]
    · simp only [h, dite_false]

/-- When `Q.col r = e_0`, the bottom quadratic block `𝒬̂` is unchanged by row-0 replacement. -/
lemma QHatMat_replaceRow0 {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (Q : Matrix (Fin k) M (ValField V)) (δ : M → ValField V) :
    QHatMat hk d (replaceRow0 hk Q δ) = QHatMat hk d Q := by
  apply Matrix.ext
  rintro ⟨⟨⟨i, j⟩, hij⟩, hi⟩ ⟨x, y⟩
  have hj : j ≠ ⟨0, by omega⟩ := botSym2Idx_snd_ne_zero (hk := hk) ⟨⟨(i, j), hij⟩, hi⟩
  simp only [QHatMat, QMat, Matrix.of_apply, qprod, Matrix.col, replaceRow0]
  simp [hi, hj]

/-- **Lemma `lem:old-potential` (`arXiv:2609.15979`)**:
If `Q.col r = e_0`, then `Ψ(Q) ≤ μ(𝒬̂) + μ(H)`. -/
theorem old_potential_le {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) (hQr : Q.col r = Pi.single ⟨0, by omega⟩ 1) :
    potential d Q ≤ mu (QHatMat hk d Q) + mu (HMat d r Q) := by
  cases hQhat : mu (QHatMat hk d Q) with
  | top => rw [top_add]; exact le_top
  | coe mQ =>
    cases hH : mu (HMat d r Q) with
    | top => rw [add_top]; exact le_top
    | coe mH =>
      rcases exists_eq_mu_of_ne_top (G := QHatMat hk d Q) (by rw [hQhat]; exact WithTop.coe_ne_top) with
        ⟨fQ, hfQ⟩
      rcases exists_eq_mu_of_ne_top (G := HMat d r Q) (by rw [hH]; exact WithTop.coe_ne_top) with
        ⟨fH, hfH⟩
      let f : Fin k ⊕ BotSym2Idx k hk → M × M := fun a =>
        match a with
        | Sum.inl j => (r, fH j)
        | Sum.inr p => fQ p
      let Mblk := ((QMat d Q).submatrix (equivTopBot hk) id).submatrix id f
      have hblk : Mblk = Matrix.fromBlocks
          ((HMat d r Q).submatrix id fH)
          (Matrix.of fun i p => QMat d Q (equivTopBot hk (Sum.inl i)) (fQ p))
          0
          ((QHatMat hk d Q).submatrix id fQ) := by
        apply Matrix.ext
        rintro (i | p) (j | q)
        · have hQr0 : Q.col r ⟨0, by omega⟩ = 1 := by rw [hQr, Pi.single_eq_same]
          change zpow (-d.dist r (fH j)) *
              qprod (Q.col r) (Q.col (fH j)) ⟨(⟨0, by omega⟩, i), Nat.zero_le i.1⟩ =
            zpow (-d.dist r (fH j)) * Q i (fH j)
          dsimp only [qprod]
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi
            simp only [ite_true, hQr0, one_mul]
            rfl
          · have hQri : Q.col r i = 0 := by rw [hQr, Pi.single_eq_of_ne hi]
            have hi' : (⟨0, by omega⟩ : Fin k) ≠ i := Ne.symm hi
            simp only [ite_eq_right_iff.mpr (fun h => (hi' h).elim), hQr0, hQri,
              one_mul, zero_mul, add_zero]
            rfl
        · rfl
        · have hp1 : Q.col r p.1.1.1 = 0 := by rw [hQr, Pi.single_eq_of_ne p.2]
          have hp2 : Q.col r p.1.1.2 = 0 := by
            rw [hQr, Pi.single_eq_of_ne (botSym2Idx_snd_ne_zero p)]
          change zpow (-d.dist r (fH j)) * qprod (Q.col r) (Q.col (fH j)) p.1 = 0
          dsimp only [qprod]
          split_ifs
          · rw [hp1, zero_mul, mul_zero]
          · rw [hp1, hp2]; ring
        · rfl
      calc potential d Q
          = mu ((QMat d Q).submatrix (equivTopBot hk) id) :=
            (mu_submatrix_row_equiv (equivTopBot hk) (QMat d Q)).symm
        _ ≤ val Mblk.det := mu_le_val_det _ f
        _ = val ((HMat d r Q).submatrix id fH).det + val ((QHatMat hk d Q).submatrix id fQ).det := by
            rw [hblk, val_det_fromBlocks_zero₂₁]
        _ = (mH : WithTop ℝ) + (mQ : WithTop ℝ) := by rw [hfH, hfQ, hH, hQhat]
        _ = (mQ : WithTop ℝ) + (mH : WithTop ℝ) := add_comm _ _

/-- **Lemma `lem:new-potential` (`arXiv:2609.15979`)**:
If `Q' = replaceRow0 Q δ` where `val (δ x) = d(r, x)` for all `x`, then
`μ(𝒬̂) + μ(Ĥ) ≤ Ψ(Q')`. -/
theorem new_potential_ge {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) (δ : M → ValField V)
    (hδ_val : ∀ x, val (δ x) = (d.dist r x : WithTop ℝ)) :
    mu (QHatMat hk d Q) + mu (HHatMat hk d r Q) ≤ potential d (replaceRow0 hk Q δ) := by
  let Q' := replaceRow0 hk Q δ
  let G_top : Matrix (Unit ⊕ TailIdx k hk) (Unit ⊕ M) (ValField V) :=
    Matrix.fromBlocks (1 : Matrix Unit Unit (ValField V)) 0 0 (HHatMat hk d r Q)
  let G_blk : Matrix ((Unit ⊕ TailIdx k hk) ⊕ BotSym2Idx k hk) ((Unit ⊕ M) ⊕ (M × M)) (ValField V) :=
    Matrix.fromBlocks G_top 0 0 (QHatMat hk d Q)
  have hmu_one : mu (1 : Matrix Unit Unit (ValField V)) = 0 := by
    apply le_antisymm
    · calc mu (1 : Matrix Unit Unit (ValField V))
          ≤ val ((1 : Matrix Unit Unit (ValField V)).submatrix id id).det := mu_le_val_det _ id
        _ = 0 := by simp
    · rw [le_mu_iff]
      intro f
      have hf : f = id := by funext ⟨⟩; rfl
      rw [hf]; simp
  have hmu_G : mu G_blk = mu (QHatMat hk d Q) + mu (HHatMat hk d r Q) := by
    rw [mu_fromBlocks_zero, mu_fromBlocks_zero, hmu_one, zero_add, add_comm]
  rw [← hmu_G]
  unfold potential
  rw [← mu_submatrix_row_equiv (equivThree hk) (QMat d Q')]
  apply mu_le_of_col_comb G_blk ((QMat d Q').submatrix (equivThree hk) id)
  rintro ⟨x, y⟩
  let c0 : ValField V := zpow (-d.dist x y) * δ x * δ y
  let c1 : ValField V := zpow (d.dist r y - d.dist x y) * δ x
  let c2 : ValField V := zpow (d.dist r x - d.dist x y) * δ y
  let coeff : (Unit ⊕ M) ⊕ (M × M) → ValField V := fun col =>
    match col with
    | Sum.inl (Sum.inl ()) => c0
    | Sum.inl (Sum.inr u) => (if u = y then c1 else 0) + (if u = x then c2 else 0)
    | Sum.inr uv => if uv = (x, y) then 1 else 0
  have htri : 0 ≤ d.dist r x + d.dist r y - d.dist x y := by
    have h := d.dist_triangle x r y
    rw [d.dist_symm x r] at h
    linarith
  have hc0 : (0 : WithTop ℝ) ≤ val c0 := by
    dsimp only [c0]
    rw [val_mul, val_mul, val_zpow, hδ_val x, hδ_val y]
    exact_mod_cast (by linarith : (0 : ℝ) ≤ -d.dist x y + d.dist r x + d.dist r y)
  have hc1 : (0 : WithTop ℝ) ≤ val c1 := by
    dsimp only [c1]
    rw [val_mul, val_zpow, hδ_val x]
    exact_mod_cast (by linarith : (0 : ℝ) ≤ d.dist r y - d.dist x y + d.dist r x)
  have hc2 : (0 : WithTop ℝ) ≤ val c2 := by
    dsimp only [c2]
    rw [val_mul, val_zpow, hδ_val y]
    exact_mod_cast (by linarith : (0 : ℝ) ≤ d.dist r x - d.dist x y + d.dist r y)
  refine ⟨coeff, ?_, ?_⟩
  · rintro ((⟨⟩ | u) | uv)
    · exact hc0
    · dsimp only [coeff]
      refine le_trans (le_min ?_ ?_) (val_add_ge _ _)
      · split_ifs
        · exact hc1
        · rw [val_zero]; exact le_top
      · split_ifs
        · exact hc2
        · rw [val_zero]; exact le_top
    · dsimp only [coeff]
      split_ifs
      · rw [val_one]
      · rw [val_zero]; exact le_top
  · rintro ((⟨⟩ | ⟨j, hj⟩) | p)
    · -- Block 1: row `e_0^2`
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
      have hsum_mid : ∑ u : M, G_blk (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr u)) *
          coeff (Sum.inl (Sum.inr u)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => by simp [G_blk, G_top]
      have hsum_bot : ∑ uv : M × M, G_blk (Sum.inl (Sum.inl ())) (Sum.inr uv) *
          coeff (Sum.inr uv) = 0 := by
        refine Finset.sum_eq_zero fun uv _ => by simp [G_blk]
      rw [hsum_mid, hsum_bot, add_zero, add_zero]
      have hG11 : G_blk (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inl ())) = 1 := by
        simp [G_blk, G_top]
      have hLHS : ((QMat d Q').submatrix (equivThree hk) id) (Sum.inl (Sum.inl ())) (x, y) =
          zpow (-d.dist x y) * (δ x * δ y) := by
        simp [equivThree, QMat, qprod, Matrix.col, Q', replaceRow0]
      rw [hG11, one_mul, hLHS]
      dsimp only [coeff, c0]; ring
    · -- Block 2: row `e_0 e_j` (`j ≠ 0`)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
      have htop0 : G_blk (Sum.inl (Sum.inr ⟨j, hj⟩)) (Sum.inl (Sum.inl ())) *
          coeff (Sum.inl (Sum.inl ())) = 0 := by simp [G_blk, G_top]
      have hbot0 : ∑ uv : M × M, G_blk (Sum.inl (Sum.inr ⟨j, hj⟩)) (Sum.inr uv) *
          coeff (Sum.inr uv) = 0 := by
        refine Finset.sum_eq_zero fun uv _ => by simp [G_blk]
      rw [htop0, zero_add, hbot0, add_zero]
      have hmid : ∑ u : M, G_blk (Sum.inl (Sum.inr ⟨j, hj⟩)) (Sum.inl (Sum.inr u)) *
          coeff (Sum.inl (Sum.inr u)) =
          HHatMat hk d r Q ⟨j, hj⟩ y * c1 + HHatMat hk d r Q ⟨j, hj⟩ x * c2 := by
        simp_rw [show ∀ u : M, G_blk (Sum.inl (Sum.inr ⟨j, hj⟩)) (Sum.inl (Sum.inr u)) =
            HHatMat hk d r Q ⟨j, hj⟩ u from fun u => rfl]
        simp only [coeff, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single y]
          · simp
          · intro u _ huy; simp [huy]
          · intro h; exact (h (Finset.mem_univ y)).elim
        · rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hux; simp [hux]
          · intro h; exact (h (Finset.mem_univ x)).elim
      rw [hmid]
      have hj' : (⟨0, by omega⟩ : Fin k) ≠ j := Ne.symm hj
      have hLHS : ((QMat d Q').submatrix (equivThree hk) id) (Sum.inl (Sum.inr ⟨j, hj⟩)) (x, y) =
          zpow (-d.dist x y) * (δ x * Q j y + Q j x * δ y) := by
        simp [equivThree, QMat, qprod, Matrix.col, Q', replaceRow0, hj, hj']
      rw [hLHS]
      dsimp only [HHatMat, Matrix.of_apply, c1, c2]
      have hz1 : zpow (V := V) (-d.dist r y) * zpow (d.dist r y - d.dist x y) = zpow (-d.dist x y) := by
        rw [← zpow_add]; congr 1; ring
      have hz2 : zpow (V := V) (-d.dist r x) * zpow (d.dist r x - d.dist x y) = zpow (-d.dist x y) := by
        rw [← zpow_add]; congr 1; ring
      calc zpow (-d.dist x y) * (δ x * Q j y + Q j x * δ y)
          = (zpow (-d.dist x y) * Q j y * δ x) + (zpow (-d.dist x y) * Q j x * δ y) := by ring
        _ = (zpow (-d.dist r y) * zpow (d.dist r y - d.dist x y) * Q j y * δ x) +
            (zpow (-d.dist r x) * zpow (d.dist r x - d.dist x y) * Q j x * δ y) := by rw [hz1, hz2]
        _ = zpow (-d.dist r y) * Q j y * (zpow (d.dist r y - d.dist x y) * δ x) +
            zpow (-d.dist r x) * Q j x * (zpow (d.dist r x - d.dist x y) * δ y) := by ring
    · -- Block 3: bottom rows `e_i e_j` (`1 ≤ i ≤ j`)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
      have htop0 : G_blk (Sum.inr p) (Sum.inl (Sum.inl ())) * coeff (Sum.inl (Sum.inl ())) = 0 := by
        simp [G_blk]
      have hmid0 : ∑ u : M, G_blk (Sum.inr p) (Sum.inl (Sum.inr u)) *
          coeff (Sum.inl (Sum.inr u)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => by simp [G_blk]
      rw [htop0, hmid0, add_zero, zero_add]
      rw [Finset.sum_eq_single (x, y)]
      · simp only [G_blk, coeff, Matrix.fromBlocks_apply₂₂, ite_true, mul_one]
        have hqhat := congrFun (congrFun (QHatMat_replaceRow0 hk d Q δ) p) (x, y)
        simpa [QHatMat, Q', equivThree] using hqhat
      · intro uv _ huv; simp [coeff, huv]
      · intro h; exact (h (Finset.mem_univ (x, y))).elim

/-- **Identity B (New Sharp Result strictly upgrading `lem:new-potential` of `arXiv:2609.15979`)**:
If `Q.col r = e_0`, `δ r = 1`, and `val (δ x) = d(r, x)` for all `x`, then
`Ψ(Q') = μ(𝒬̂) + μ(Ĥ)` **with exact equality** (zero slack on every step!). -/
theorem new_potential_eq {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) (hQr : Q.col r = Pi.single ⟨0, by omega⟩ 1)
    (δ : M → ValField V) (hδr : δ r = 1) (hδ_val : ∀ x, val (δ x) = (d.dist r x : WithTop ℝ)) :
    potential d (replaceRow0 hk Q δ) = mu (QHatMat hk d Q) + mu (HHatMat hk d r Q) := by
  let Q' := replaceRow0 hk Q δ
  apply le_antisymm _ (new_potential_ge hk d r Q δ hδ_val)
  cases hQhat : mu (QHatMat hk d Q) with
  | top => rw [top_add]; exact le_top
  | coe mQ =>
    cases hHhat : mu (HHatMat hk d r Q) with
    | top => rw [add_top]; exact le_top
    | coe mH =>
      rcases exists_eq_mu_of_ne_top (G := QHatMat hk d Q) (by rw [hQhat]; exact WithTop.coe_ne_top) with
        ⟨fQ, hfQ⟩
      rcases exists_eq_mu_of_ne_top (G := HHatMat hk d r Q) (by rw [hHhat]; exact WithTop.coe_ne_top) with
        ⟨fH, hfH⟩
      have hQ'r : Q'.col r = Pi.single ⟨0, by omega⟩ 1 := by
        funext i
        simp only [Q', replaceRow0, Matrix.col, Matrix.of_apply, Pi.single_apply]
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp [hδr]
        · have := congrFun hQr i
          simpa [Matrix.col, Pi.single_apply, hi] using this
      let f : (Unit ⊕ TailIdx k hk) ⊕ BotSym2Idx k hk → M × M := fun a =>
        match a with
        | Sum.inl (Sum.inl ()) => (r, r)
        | Sum.inl (Sum.inr j) => (r, fH j)
        | Sum.inr p => fQ p
      let Mblk := ((QMat d Q').submatrix (equivThree hk) id).submatrix id f
      let U : Matrix (Unit ⊕ TailIdx k hk) (Unit ⊕ TailIdx k hk) (ValField V) :=
        Matrix.fromBlocks (1 : Matrix Unit Unit (ValField V))
          (Matrix.of fun _ j => zpow (-d.dist r (fH j)) * δ (fH j))
          0
          ((HHatMat hk d r Q).submatrix id fH)
      have hblk : Mblk = Matrix.fromBlocks U
          (Matrix.of fun a q => QMat d Q' (equivThree hk (Sum.inl a)) (fQ q))
          0
          ((QHatMat hk d Q).submatrix id fQ) := by
        have hQ'r0 : Q'.col r ⟨0, by omega⟩ = 1 := by rw [hQ'r, Pi.single_eq_same]
        apply Matrix.ext
        rintro ((⟨⟩ | ⟨i, hi⟩) | p) ((⟨⟩ | ⟨j, hj⟩) | q)
        · change zpow (-d.dist r r) * qprod (Q'.col r) (Q'.col r) ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩ = 1
          dsimp only [qprod]
          rw [if_pos rfl, hQ'r0, d.dist_self, neg_zero, zpow_zero, one_mul, one_mul]
        · change zpow (-d.dist r (fH ⟨j, hj⟩)) *
              qprod (Q'.col r) (Q'.col (fH ⟨j, hj⟩)) ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩ =
            zpow (-d.dist r (fH ⟨j, hj⟩)) * δ (fH ⟨j, hj⟩)
          dsimp only [qprod]
          simp only [ite_true, hQ'r0, one_mul]
          change zpow (-d.dist r (fH ⟨j, hj⟩)) * Q' ⟨0, by omega⟩ (fH ⟨j, hj⟩) = _
          simp [Q', replaceRow0]
        · rfl
        · have hQ'ri : Q'.col r i = 0 := by rw [hQ'r, Pi.single_eq_of_ne hi]
          have hi' : (⟨0, by omega⟩ : Fin k) ≠ i := Ne.symm hi
          change zpow (-d.dist r r) * qprod (Q'.col r) (Q'.col r) ⟨(⟨0, by omega⟩, i), Nat.zero_le i.1⟩ = 0
          dsimp only [qprod]
          rw [if_neg hi', hQ'ri, mul_zero, zero_mul, add_zero, mul_zero]
        · have hQ'ri : Q'.col r i = 0 := by rw [hQ'r, Pi.single_eq_of_ne hi]
          have hi' : (⟨0, by omega⟩ : Fin k) ≠ i := Ne.symm hi
          change zpow (-d.dist r (fH ⟨j, hj⟩)) *
              qprod (Q'.col r) (Q'.col (fH ⟨j, hj⟩)) ⟨(⟨0, by omega⟩, i), Nat.zero_le i.1⟩ =
            zpow (-d.dist r (fH ⟨j, hj⟩)) * Q i (fH ⟨j, hj⟩)
          dsimp only [qprod]
          simp only [ite_eq_right_iff.mpr (fun h => (hi' h).elim), hQ'r0, hQ'ri,
            one_mul, zero_mul, add_zero]
          change zpow (-d.dist r (fH ⟨j, hj⟩)) * Q' i (fH ⟨j, hj⟩) =
            zpow (-d.dist r (fH ⟨j, hj⟩)) * Q i (fH ⟨j, hj⟩)
          simp [Q', replaceRow0, hi]
        · rfl
        · have hp1 : Q'.col r p.1.1.1 = 0 := by rw [hQ'r, Pi.single_eq_of_ne p.2]
          have hp2 : Q'.col r p.1.1.2 = 0 := by rw [hQ'r, Pi.single_eq_of_ne (botSym2Idx_snd_ne_zero p)]
          change zpow (-d.dist r r) * qprod (Q'.col r) (Q'.col r) p.1 = 0
          dsimp only [qprod]
          split_ifs
          · rw [hp1, zero_mul, mul_zero]
          · rw [hp1, hp2]; ring
        · have hp1 : Q'.col r p.1.1.1 = 0 := by rw [hQ'r, Pi.single_eq_of_ne p.2]
          have hp2 : Q'.col r p.1.1.2 = 0 := by rw [hQ'r, Pi.single_eq_of_ne (botSym2Idx_snd_ne_zero p)]
          change zpow (-d.dist r (fH ⟨j, hj⟩)) * qprod (Q'.col r) (Q'.col (fH ⟨j, hj⟩)) p.1 = 0
          dsimp only [qprod]
          split_ifs
          · rw [hp1, zero_mul, mul_zero]
          · rw [hp1, hp2]; ring
        · have hqhat := congrFun (congrFun (QHatMat_replaceRow0 hk d Q δ) p) (fQ q)
          change QMat d Q' p.1 (fQ q) = QHatMat hk d Q p (fQ q)
          exact hqhat
      calc potential d Q'
          = mu ((QMat d Q').submatrix (equivThree hk) id) :=
            (mu_submatrix_row_equiv (equivThree hk) (QMat d Q')).symm
        _ ≤ val Mblk.det := mu_le_val_det _ f
        _ = val U.det + val ((QHatMat hk d Q).submatrix id fQ).det := by
            rw [hblk, val_det_fromBlocks_zero₂₁]
        _ = (val (1 : Matrix Unit Unit (ValField V)).det + val ((HHatMat hk d r Q).submatrix id fH).det) +
            val ((QHatMat hk d Q).submatrix id fQ).det := by
            rw [val_det_fromBlocks_zero₂₁]
        _ = (mQ : WithTop ℝ) + (mH : WithTop ℝ) := by
            rw [Matrix.det_one, val_one, zero_add, hfH, hfQ, hHhat, hQhat, add_comm]

/-- Key relation between `Ĥ` minors and `H` minors containing column `r` (when `Q.col r = e_0`):
`det(e_0, h_{y_1}, ..., h_{y_{k-1}}) = det(π h_{y_1}, ..., π h_{y_{k-1}})`. -/
lemma det_HMat_cons_eq_det_HHatMat {k : ℕ} (hk : 1 ≤ k) (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) (hQr : Q.col r = Pi.single ⟨0, by omega⟩ 1)
    (y : TailIdx k hk → M) :
    let yExt : Fin k → M := fun i =>
      if hi : i = ⟨0, by omega⟩ then r else y ⟨i, hi⟩
    ((HMat d r Q).submatrix id yExt).det = ((HHatMat hk d r Q).submatrix id y).det := by
  intro yExt
  rw [← Matrix.det_submatrix_equiv_self (equivHeadTail hk)]
  have hblk : ((HMat d r Q).submatrix id yExt).submatrix (equivHeadTail hk) (equivHeadTail hk) =
      Matrix.fromBlocks (1 : Matrix Unit Unit (ValField V))
        (Matrix.of fun _ j => HMat d r Q ⟨0, by omega⟩ (y j))
        0
        ((HHatMat hk d r Q).submatrix id y) := by
    apply Matrix.ext
    rintro (⟨⟩ | ⟨i, hi⟩) (⟨⟩ | ⟨j, hj⟩)
    · have h0 : Q ⟨0, by omega⟩ r = 1 := by
        have := congrFun hQr ⟨0, by omega⟩
        simpa [Matrix.col] using this
      simp [HMat, yExt, equivHeadTail, d.dist_self, zpow_zero, h0]
    · simp [HMat, yExt, equivHeadTail, hj]
    · have hi0 : Q i r = 0 := by
        have := congrFun hQr i
        simpa [Matrix.col, Pi.single_apply, hi] using this
      simp [HMat, yExt, equivHeadTail, hi0]
    · simp [HMat, HHatMat, yExt, equivHeadTail, hj]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Determinant of a submatrix of `HMat d r Q` equals `z^{-∑ d(r, x_j)}` times the determinant
of the corresponding submatrix of `Q`. -/
lemma det_HMat_submatrix {k : ℕ} (d : MetricData M) (r : M)
    (Q : Matrix (Fin k) M (ValField V)) (x : Fin k → M) :
    ((HMat d r Q).submatrix id x).det =
      (∏ j : Fin k, zpow (-d.dist r (x j))) * (Q.submatrix id x).det := by
  have hmul : (HMat d r Q).submatrix id x =
      (Q.submatrix id x) * Matrix.diagonal (fun j => zpow (-d.dist r (x j))) := by
    apply Matrix.ext; intro i j
    simp [HMat, Matrix.mul_diagonal, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- **Lemma `lem:extended-cost` (`arXiv:2609.15979`)**:
For every configuration `X`, `(w'(X) - w(X)) + μ(H) ≤ μ(Ĥ)`. -/
theorem extended_cost_le {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (w : Config M k → ℝ) (r : M) (Q : Matrix (Fin k) M (ValField V))
    (hQr : Q.col r = Pi.single ⟨0, by omega⟩ 1)
    (hQ_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (Q.submatrix id x).det =
        (w ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ))
    (X : Config M k) :
    ((workStep hk d w r X - w X : ℝ) : WithTop ℝ) + mu (HMat d r Q) ≤ mu (HHatMat hk d r Q) := by
  by_cases hr : r ∈ X.1
  · rw [workStep_of_mem hk d w hr, sub_self, WithTop.coe_zero, zero_add, le_mu_iff]
    intro y
    rw [← det_HMat_cons_eq_det_HHatMat hk d r Q hQr y]
    exact mu_le_val_det (HMat d r Q) _
  · rcases exists_enum_config X with ⟨x, hx_inj, hx_img⟩
    let i0 : Fin k := ⟨0, by omega⟩
    let A : Matrix (Fin k) (Fin k) (ValField V) := Q.submatrix id x
    have hA_val : val A.det = (w X : WithTop ℝ) := by
      have h := hQ_val x hx_inj
      have hcfg : (⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]⟩ : Config M k) = X :=
        Subtype.ext hx_img.symm
      rwa [hcfg] at h
    have hA_det_ne : A.det ≠ 0 := by
      intro h0; rw [h0, val_zero] at hA_val; exact WithTop.top_ne_coe hA_val
    have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
    let c : Fin k → ValField V := A⁻¹ *ᵥ Pi.single i0 1
    have hAc : A *ᵥ c = Pi.single i0 1 := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
    -- Cramer's rule: `c j * det A = det (Q.submatrix id (Function.update x j r))`
    have hcramer : ∀ j : Fin k,
        c j * A.det = (Q.submatrix id (Function.update x j r)).det := by
      intro j
      have hcol_eq : Q.submatrix id (Function.update x j r) =
          A.updateCol j (fun i => ∑ l : Fin k, c l • A i l) := by
        apply Matrix.ext; intro i l
        by_cases hlj : l = j
        · subst hlj
          simp only [Matrix.submatrix_apply, id_eq, Function.update_self, Matrix.updateCol_self]
          have h1 : Q i r = (Pi.single (M := fun _ => ValField V) i0 1) i := by
            have := congrFun hQr i; simpa [Matrix.col, i0] using this
          rw [h1, ← hAc]
          simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
          refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        · simp [A, hlj]
      rw [hcol_eq]
      have hsum_det : (A.updateCol j (fun i => ∑ l : Fin k, c l • A i l)).det =
          ∑ l : Fin k, c l * (A.updateCol j (A.col l)).det := by
        rw [det_updateCol_sum_vec A j Finset.univ (fun l i => c l • A i l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hsmul : (fun i => c l • A i l) = c l • A.col l := rfl
        rw [hsmul, Matrix.det_updateCol_smul]
      rw [hsum_det, Finset.sum_eq_single j]
      · have hself : A.updateCol j (A.col j) = A := Matrix.updateCol_eq_self A j
        rw [hself]
      · intro l _ hlj
        have hzero : (A.updateCol j (A.col l)).det = 0 := by
          apply Matrix.det_zero_of_column_eq hlj.symm
          intro i
          simp [Matrix.updateCol_self, Matrix.updateCol_ne hlj, Matrix.col]
        rw [hzero, mul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    -- Valuation bound on `c j * zpow (d(r, x j))`: `≥ w'(X) - w(X)`
    have hc_bound : ∀ j : Fin k,
        ((workStep hk d w r X - w X : ℝ) : WithTop ℝ) ≤ val (c j * zpow (d.dist r (x j))) := by
      intro j
      have hr' : r ∉ Finset.univ.image x := hx_img ▸ hr
      have hinj := injective_update_of_notMem hx_inj hr' j
      have hxjm : x j ∈ X.1 := by rw [hx_img]; exact Finset.mem_image_of_mem x (Finset.mem_univ j)
      have hdet_j : val (Q.submatrix id (Function.update x j r)).det =
          (w (replaceConfig X hxjm hr) : WithTop ℝ) := by
        have h := hQ_val (Function.update x j r) hinj
        have hcfg : (⟨Finset.univ.image (Function.update x j r),
              by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩ : Config M k) =
            replaceConfig X hxjm hr := by
          apply Subtype.ext
          change Finset.univ.image (Function.update x j r) = insert r (X.1.erase (x j))
          rw [image_update_eq_replace hx_inj hr' j, hx_img]
        rwa [hcfg] at h
      have hcj_val : val (c j) + (w X : WithTop ℝ) = (w (replaceConfig X hxjm hr) : WithTop ℝ) := by
        rw [← hA_val, ← val_mul, hcramer j, hdet_j]
      have hcj_eq : val (c j) = ((w (replaceConfig X hxjm hr) - w X : ℝ) : WithTop ℝ) := by
        cases hcv : val (c j) with
        | top =>
          rw [hcv, top_add] at hcj_val
          exact (WithTop.top_ne_coe hcj_val).elim
        | coe v =>
          rw [hcv] at hcj_val
          have hv : v + w X = w (replaceConfig X hxjm hr) :=
            WithTop.coe_inj.mp (by simpa [WithTop.coe_add] using hcj_val)
          exact congrArg WithTop.some (by linarith)
      rw [val_mul, hcj_eq, val_zpow]
      have hstep := workStep_le_replace hk d w hr hxjm
      exact_mod_cast (by linarith : workStep hk d w r X - w X ≤
        (w (replaceConfig X hxjm hr) - w X) + d.dist r (x j))
    -- Now bound every minor `y` of `Ĥ` via `eq:cramer-minor`
    rw [le_mu_iff]
    intro y
    let yExt : Fin k → M := fun i => if hi : i = i0 then r else y ⟨i, hi⟩
    rw [← det_HMat_cons_eq_det_HHatMat hk d r Q hQr y]
    have hcol0 : (HMat d r Q).submatrix id yExt =
        ((HMat d r Q).submatrix id yExt).updateCol i0
          (fun i => ∑ j : Fin k, (c j * zpow (d.dist r (x j))) • HMat d r Q i (x j)) := by
      apply Matrix.ext; intro i l
      by_cases hl : l = i0
      · subst hl
        simp only [Matrix.submatrix_apply, id_eq, yExt, dite_true, Matrix.updateCol_self]
        have hHr : HMat d r Q i r = (Pi.single (M := fun _ => ValField V) i0 1) i := by
          have h := congrFun hQr i
          simp only [HMat, Matrix.of_apply, d.dist_self, neg_zero, zpow_zero, one_mul]
          simpa [Matrix.col, i0] using h
        rw [hHr, ← hAc]
        simp only [Matrix.mulVec, dotProduct, smul_eq_mul, HMat, Matrix.of_apply, A, Matrix.submatrix_apply, id_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hz : zpow (V := V) (d.dist r (x j)) * zpow (-d.dist r (x j)) = 1 := by
          rw [← zpow_add, add_neg_cancel, zpow_zero]
        calc Q i (x j) * c j = c j * 1 * Q i (x j) := by ring
          _ = c j * (zpow (d.dist r (x j)) * zpow (-d.dist r (x j))) * Q i (x j) := by rw [hz]
          _ = c j * zpow (d.dist r (x j)) * (zpow (-d.dist r (x j)) * Q i (x j)) := by ring
      · simp [Matrix.updateCol_ne hl]
    rw [hcol0, det_updateCol_sum_vec ((HMat d r Q).submatrix id yExt) i0 Finset.univ
      (fun j i => (c j * zpow (d.dist r (x j))) • HMat d r Q i (x j))]
    refine val_sum_ge_of_forall fun j _ => ?_
    have hsmul : (fun i => (c j * zpow (d.dist r (x j))) • HMat d r Q i (x j)) =
        (c j * zpow (d.dist r (x j))) • (HMat d r Q).col (x j) := rfl
    rw [hsmul, Matrix.det_updateCol_smul, val_mul]
    have hupd_eq : ((HMat d r Q).submatrix id yExt).updateCol i0 ((HMat d r Q).col (x j)) =
        (HMat d r Q).submatrix id (Function.update yExt i0 (x j)) := by
      apply Matrix.ext; intro i l
      by_cases hl : l = i0
      · subst hl; simp [Matrix.col]
      · simp [Matrix.updateCol_ne hl, Function.update_of_ne hl]
    rw [hupd_eq]
    exact add_le_add (hc_bound j) (mu_le_val_det (HMat d r Q) (Function.update yExt i0 (x j)))

/-- **Identity A (New Sharp Result strictly upgrading `lem:extended-cost` of `arXiv:2609.15979`)**:
`ExtCost + μ(H) = μ(Ĥ)` **with exact equality** (zero slack on every step!). -/
theorem extended_cost_eq {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (t : ℕ)
    (Q : Matrix (Fin k) M (ValField V))
    (hQr : Q.col (reqs t) = Pi.single ⟨0, by omega⟩ 1)
    (hQ_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (Q.submatrix id x).det =
        (workFn hk d c0 reqs t
          ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ)) :
    (extCost hk d c0 reqs t : WithTop ℝ) + mu (HMat d (reqs t) Q) =
      mu (HHatMat hk d (reqs t) Q) := by
  let r := reqs t
  let w := workFn hk d c0 reqs t
  apply le_antisymm
  · rcases exists_config_extCost hk d c0 reqs t with ⟨X, hX⟩
    rw [← hX]
    exact extended_cost_le hk d w r Q hQr hQ_val X
  · have hmuH_ne_top : mu (HMat d r Q) ≠ ⊤ := by
      rcases exists_enum_config c0 with ⟨s, hs_inj, _⟩
      intro htop
      have hle := mu_le_val_det (HMat d r Q) s
      rw [htop, top_le_iff] at hle
      rw [det_HMat_submatrix, val_mul, val_prod, hQ_val s hs_inj] at hle
      simp_rw [val_zpow] at hle
      rw [coe_sum_withTop, ← WithTop.coe_add] at hle
      exact WithTop.coe_ne_top hle
    rcases exists_eq_mu_of_ne_top hmuH_ne_top with ⟨x, hx_mu⟩
    have hx_det_ne : ((HMat d r Q).submatrix id x).det ≠ 0 := by
      intro h0
      rw [h0, val_zero] at hx_mu
      exact hmuH_ne_top hx_mu.symm
    have hx_inj : Function.Injective x := by
      intro a b hab
      by_contra hne
      apply hx_det_ne
      apply Matrix.det_zero_of_column_eq hne
      intro i; simp [hab]
    let X : Config M k := ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]⟩
    have hmuH_eq : mu (HMat d r Q) = ((w X - ∑ j : Fin k, d.dist r (x j) : ℝ) : WithTop ℝ) := by
      rw [← hx_mu, det_HMat_submatrix, val_mul, val_prod, hQ_val x hx_inj]
      simp_rw [val_zpow]
      rw [coe_sum_withTop, ← WithTop.coe_add, Finset.sum_neg_distrib]
      congr 1; ring
    let i0 : Fin k := ⟨0, by omega⟩
    by_cases hr : r ∈ X.1
    · rcases Finset.mem_image.mp hr with ⟨j₀, _, hj₀⟩
      let σ : Equiv.Perm (Fin k) := Equiv.swap i0 j₀
      let y : TailIdx k hk → M := fun i => x (σ i.1)
      have hy_ext : (fun i : Fin k => if hi : i = i0 then r else y ⟨i, hi⟩) = x ∘ σ := by
        funext i
        by_cases hi : i = i0
        · subst hi; simp [σ, hj₀]
        · simp [hi, y]
      have hle_Hhat : mu (HHatMat hk d r Q) ≤ mu (HMat d r Q) := by
        calc mu (HHatMat hk d r Q)
            ≤ val ((HHatMat hk d r Q).submatrix id y).det := mu_le_val_det _ y
          _ = val ((HMat d r Q).submatrix id (x ∘ σ)).det := by
              rw [← det_HMat_cons_eq_det_HHatMat hk d r Q hQr y, hy_ext]
          _ = val (((HMat d r Q).submatrix id x).submatrix id σ).det := rfl
          _ = val ((HMat d r Q).submatrix id x).det := by
              rw [Matrix.det_permute', val_mul, val_intCast_units, zero_add]
          _ = mu (HMat d r Q) := hx_mu
      have h0 : (0 : WithTop ℝ) ≤ (extCost hk d c0 reqs t : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (extCost_nonneg hk d c0 reqs t)
      calc mu (HHatMat hk d r Q) ≤ mu (HMat d r Q) := hle_Hhat
        _ = 0 + mu (HMat d r Q) := (zero_add _).symm
        _ ≤ (extCost hk d c0 reqs t : WithTop ℝ) + mu (HMat d r Q) := add_le_add h0 le_rfl
    · rcases exists_mem_workStep hk d w hr with ⟨u, huX, hstep⟩
      rcases Finset.mem_image.mp huX with ⟨j₀, _, rfl⟩
      let x' : Fin k → M := Function.update x j₀ r
      have hr' : r ∉ Finset.univ.image x := hr
      have hx'_inj : Function.Injective x' := injective_update_of_notMem hx_inj hr' j₀
      let σ : Equiv.Perm (Fin k) := Equiv.swap i0 j₀
      let y : TailIdx k hk → M := fun i => x' (σ i.1)
      have hy_ext : (fun i : Fin k => if hi : i = i0 then r else y ⟨i, hi⟩) = x' ∘ σ := by
        funext i
        by_cases hi : i = i0
        · subst hi; simp [σ, x']
        · simp [hi, y]
      have hsum_upd : ∑ j : Fin k, d.dist r (x' j) = (∑ j : Fin k, d.dist r (x j)) - d.dist r (x j₀) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => d.dist r (x' j)) (Finset.mem_univ j₀)]
        rw [← Finset.add_sum_erase Finset.univ (fun j => d.dist r (x j)) (Finset.mem_univ j₀)]
        have h0 : d.dist r (x' j₀) = 0 := by simp [x', d.dist_self]
        have hrest : ∑ j ∈ Finset.univ.erase j₀, d.dist r (x' j) =
            ∑ j ∈ Finset.univ.erase j₀, d.dist r (x j) :=
          Finset.sum_congr rfl fun j hj => by simp [x', (Finset.mem_erase.mp hj).1]
        rw [h0, zero_add, hrest]; ring
      have hX'_eq : (⟨Finset.univ.image x', by rw [Finset.card_image_of_injective _ hx'_inj, Finset.card_fin]⟩ : Config M k) =
          replaceConfig X huX hr :=
        Subtype.ext (image_update_eq_replace hx_inj hr' j₀)
      have hval_x' : val ((HMat d r Q).submatrix id x').det =
          ((workStep hk d w r X - ∑ j : Fin k, d.dist r (x j) : ℝ) : WithTop ℝ) := by
        rw [det_HMat_submatrix, val_mul, val_prod, hQ_val x' hx'_inj, hX'_eq]
        simp_rw [val_zpow]
        rw [coe_sum_withTop, ← WithTop.coe_add, Finset.sum_neg_distrib, hsum_upd]
        congr 1
        linarith
      calc mu (HHatMat hk d r Q)
          ≤ val ((HHatMat hk d r Q).submatrix id y).det := mu_le_val_det _ y
        _ = val ((HMat d r Q).submatrix id (x' ∘ σ)).det := by
            rw [← det_HMat_cons_eq_det_HHatMat hk d r Q hQr y, hy_ext]
        _ = val (((HMat d r Q).submatrix id x').submatrix id σ).det := rfl
        _ = val ((HMat d r Q).submatrix id x').det := by
            rw [Matrix.det_permute', val_mul, val_intCast_units, zero_add]
        _ = ((workStep hk d w r X - ∑ j : Fin k, d.dist r (x j) : ℝ) : WithTop ℝ) := hval_x'
        _ ≤ (extCost hk d c0 reqs t : WithTop ℝ) + mu (HMat d r Q) := by
            rw [hmuH_eq, ← WithTop.coe_add]
            have hle : workStep hk d w r X - w X ≤ extCost hk d c0 reqs t :=
              sub_le_extCost hk d c0 reqs t X
            exact WithTop.coe_le_coe.mpr (by linarith)

/-- **Lemma `lem:terminal-bound` (`arXiv:2609.15979`)**:
For every state representing `w` and every configuration `X`,
`Ψ(Q) ≤ (k + 1) * w(X) - cl(X)`. -/
theorem terminal_bound {k : ℕ} (d : MetricData M) (w : Config M k → ℝ)
    (Q : Matrix (Fin k) M (ValField V))
    (hQ_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (Q.submatrix id x).det =
        (w ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ))
    (X : Config M k) :
    potential d Q ≤ ((((k + 1 : ℕ) : ℝ) * w X - cliqueWeight d X : ℝ) : WithTop ℝ) := by
  rcases exists_enum_config X with ⟨x, hx_inj, hx_img⟩
  let A : Matrix (Fin k) (Fin k) (ValField V) := Q.submatrix id x
  let f : Sym2Idx k → M × M := fun p => (x p.1.1, x p.1.2)
  have hsub : (QMat d Q).submatrix id f =
      sym2Map A * Matrix.diagonal (fun p : Sym2Idx k => zpow (-d.dist (x p.1.1) (x p.1.2))) := by
    apply Matrix.ext; intro p q
    simp only [Matrix.submatrix_apply, id_eq, f, QMat, Matrix.of_apply, Matrix.mul_diagonal,
      sym2Map]
    have hcol : ∀ i : Fin k, A.col i = Q.col (x i) := fun i => rfl
    rw [hcol, hcol, mul_comm]
  have hA_val : val A.det = (w X : WithTop ℝ) := by
    have h := hQ_val x hx_inj
    have hcfg : (⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]⟩ : Config M k) = X :=
      Subtype.ext hx_img.symm
    rwa [hcfg] at h
  calc potential d Q
      ≤ val ((QMat d Q).submatrix id f).det := mu_le_val_det (QMat d Q) f
    _ = val (sym2Map A).det + val (Matrix.diagonal (fun p : Sym2Idx k => zpow (-d.dist (x p.1.1) (x p.1.2)))).det := by
        rw [hsub, Matrix.det_mul, val_mul]
    _ = (k + 1) • val A.det + ∑ p : Sym2Idx k, ((-d.dist (x p.1.1) (x p.1.2) : ℝ) : WithTop ℝ) := by
        rw [det_sym2Map, val_pow, Matrix.det_diagonal, val_prod]
        simp_rw [val_zpow]
    _ = ((((k + 1 : ℕ) : ℝ) * w X - cliqueWeight d X : ℝ) : WithTop ℝ) := by
        rw [hA_val]
        have hnsmul : (k + 1) • (w X : WithTop ℝ) = ((((k + 1 : ℕ) : ℝ) * w X : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_nsmul, nsmul_eq_mul]
        have hsum : (∑ p : Sym2Idx k, ((-d.dist (x p.1.1) (x p.1.2) : ℝ) : WithTop ℝ)) =
            ((-cliqueWeight d X : ℝ) : WithTop ℝ) := by
          rw [coe_sum_withTop, Finset.sum_neg_distrib, sum_sym2Idx_dist_eq_cliqueWeight d hx_inj X hx_img]
        rw [hnsmul, hsum, ← WithTop.coe_add, sub_eq_add_neg]

/-- **Lemma `lem:initial-bound` (`arXiv:2609.15979`)**:
The initial potential satisfies `Ψ_0 = -cl(c0)`. -/
theorem initial_potential_eq {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (s : Fin k → M)
    (hs_inj : Function.Injective s) (hs_img : c0.1 = Finset.univ.image s) :
    potential d (initLiftState hk d c0 reqs s hs_inj hs_img).mat =
      ((-cliqueWeight d c0 : ℝ) : WithTop ℝ) := by
  let st0 := initLiftState hk d c0 reqs s hs_inj hs_img
  apply le_antisymm
  · have h := terminal_bound d (workFn hk d c0 reqs 0) st0.mat st0.det_val c0
    simpa [workFn, configDist_self] using h
  · have hentry : ∀ (p : Sym2Idx k) (xy : M × M),
        ((-d.dist (s p.1.1) (s p.1.2) : ℝ) : WithTop ℝ) ≤ val (QMat d st0.mat p xy) := by
      rintro ⟨⟨i, j⟩, hij⟩ ⟨x, y⟩
      have hcol : ∀ (u : M) (a : Fin k),
          st0.mat.col u a = var (Sum.inl (a, u) : ServerVar k M) * zpow (d.dist (s a) u) :=
        fun _ _ => rfl
      have hq : ∀ (a : Fin k) (u : M),
          val (st0.mat.col u a) = (d.dist (s a) u : WithTop ℝ) := by
        intro a u; rw [hcol, val_mul, val_var, val_zpow, zero_add]
      dsimp only [QMat, Matrix.of_apply, qprod]
      split_ifs with h
      · subst h
        rw [val_mul, val_mul, val_zpow, hq i x, hq i y]
        have htri : d.dist x y ≤ d.dist (s i) x + d.dist (s i) y := by
          rw [d.dist_symm (s i) x]; exact d.dist_triangle x (s i) y
        rw [d.dist_self]
        exact_mod_cast (by linarith : (0 : ℝ) ≤ -d.dist x y + (d.dist (s i) x + d.dist (s i) y))
      · rw [val_mul, val_zpow]
        have h1 : ((-d.dist (s i) (s j) : ℝ) : WithTop ℝ) ≤
            ((-d.dist x y : ℝ) : WithTop ℝ) + val (st0.mat.col x i * st0.mat.col y j) := by
          rw [val_mul, hq i x, hq j y]
          have htri1 := d.dist_triangle x (s i) y
          have htri2 := d.dist_triangle (s i) (s j) y
          rw [d.dist_symm x (s i)] at htri1
          exact_mod_cast (by linarith : -d.dist (s i) (s j) ≤ -d.dist x y + (d.dist (s i) x + d.dist (s j) y))
        have h2 : ((-d.dist (s i) (s j) : ℝ) : WithTop ℝ) ≤
            ((-d.dist x y : ℝ) : WithTop ℝ) + val (st0.mat.col x j * st0.mat.col y i) := by
          rw [val_mul, hq j x, hq i y]
          have htri1 := d.dist_triangle x (s j) y
          have htri2 := d.dist_triangle (s j) (s i) y
          rw [d.dist_symm x (s j)] at htri1
          rw [d.dist_symm (s j) (s i)] at htri2
          exact_mod_cast (by linarith : -d.dist (s i) (s j) ≤ -d.dist x y + (d.dist (s j) x + d.dist (s i) y))
        have hmin' : ((-d.dist (s i) (s j) : ℝ) : WithTop ℝ) ≤
            ((-d.dist x y : ℝ) : WithTop ℝ) +
              min (val (st0.mat.col x i * st0.mat.col y j))
                  (val (st0.mat.col x j * st0.mat.col y i)) := by
          rw [add_min]; exact le_min h1 h2
        exact le_trans hmin' (add_le_add le_rfl (val_add_ge _ _))
    rw [potential, le_mu_iff]
    intro f
    rw [Matrix.det_apply]
    refine val_sum_ge_of_forall fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, val_mul, val_intCast_units, zero_add, val_prod]
    have hsum_le : (∑ p : Sym2Idx k, ((-d.dist (s (σ p).1.1) (s (σ p).1.2) : ℝ) : WithTop ℝ)) ≤
        ∑ p : Sym2Idx k, val ((QMat d st0.mat).submatrix id f (σ p) p) :=
      Finset.sum_le_sum fun p _ => hentry (σ p) (f p)
    have hsum_eq : (∑ p : Sym2Idx k, ((-d.dist (s (σ p).1.1) (s (σ p).1.2) : ℝ) : WithTop ℝ)) =
        ((-cliqueWeight d c0 : ℝ) : WithTop ℝ) := by
      rw [Equiv.sum_comp σ (fun p : Sym2Idx k => ((-d.dist (s p.1.1) (s p.1.2) : ℝ) : WithTop ℝ))]
      rw [coe_sum_withTop, Finset.sum_neg_distrib, sum_sym2Idx_dist_eq_cliqueWeight d hs_inj c0 hs_img]
    rwa [hsum_eq] at hsum_le

end PotentialDefs

section MainTheorems

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **Corollary `cor:step` (`arXiv:2609.15979`)**:
Along the algebraic state sequence `liftSeq`, each step satisfies
`ExtCost_t + Ψ_t ≤ Ψ_{t+1}` (in `WithTop ℝ`, with both potentials finite). -/
theorem potential_step_bound {k : ℕ} (hk2 : 2 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (s : Fin k → M)
    (hs_inj : Function.Injective s) (hs_img : c0.1 = Finset.univ.image s) (t : ℕ) :
    let st := liftSeq hk2 d c0 reqs s hs_inj hs_img
    (extCost (by omega) d c0 reqs t : WithTop ℝ) + potential d (st t).mat ≤
      potential d (st (t + 1)).mat := by
  intro st
  let step := mkLiftStep hk2 (st t)
  have hnorm_psi : potential d step.normMat = potential d (st t).mat := by
    rw [step.normMat_eq, potential_mul_left_det_one d step.B step.B_det]
  have hnorm_val : ∀ (x : Fin k → M) (hx : Function.Injective x),
      val (step.normMat.submatrix id x).det =
        (workFn (by omega) d c0 reqs t
          ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩ : WithTop ℝ) := by
    intro x hx
    have hsub : step.normMat.submatrix id x = step.B * (st t).mat.submatrix id x := by
      rw [step.normMat_eq]; apply Matrix.ext; intro i j; simp [Matrix.mul_apply]
    rw [hsub, Matrix.det_mul, step.B_det, one_mul]
    exact (st t).det_val x hx
  have hδ_val : ∀ x, val (step.δ x) = (d.dist (reqs t) x : WithTop ℝ) := by
    intro x
    rw [step.δ_eq]
    by_cases hx : x = reqs t
    · subst hx; simp [d.dist_self]
    · simp [hx, val_mul, val_var, val_zpow]
  have hδr : step.δ (reqs t) = 1 := by rw [step.δ_eq]; simp
  have hold := old_potential_le (by omega) d (reqs t) step.normMat step.normMat_col_r
  have hnew := new_potential_eq (by omega) d (reqs t) step.normMat step.normMat_col_r step.δ hδr hδ_val
  have hext := extended_cost_eq (by omega) d c0 reqs t step.normMat step.normMat_col_r hnorm_val
  have hnext : (st (t + 1)).mat = replaceRow0 (by omega) step.normMat step.δ := step.next_mat_eq
  rw [← hnorm_psi, hnext, hnew]
  calc (extCost (by omega) d c0 reqs t : WithTop ℝ) + potential d step.normMat
      ≤ (extCost (by omega) d c0 reqs t : WithTop ℝ) +
          (mu (QHatMat (by omega) d step.normMat) + mu (HMat d (reqs t) step.normMat)) :=
        add_le_add le_rfl hold
    _ = mu (QHatMat (by omega) d step.normMat) +
          ((extCost (by omega) d c0 reqs t : WithTop ℝ) + mu (HMat d (reqs t) step.normMat)) := by
        ac_rfl
    _ = mu (QHatMat (by omega) d step.normMat) + mu (HHatMat (by omega) d (reqs t) step.normMat) := by
        rw [hext]

/-- **Theorem `thm:finite` (eq. `eq:finite-E` of `arXiv:2609.15979`)** for `k ≥ 2`:
For every finite request sequence of length `T` and every final configuration `X`,
`∑_{t=0}^{T-1} ExtCost_t ≤ (k + 1) * w_T(X) + cl(c0) - cl(X)`. -/
theorem extended_cost_theorem {k : ℕ} (hk2 : 2 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (T : ℕ) (X : Config M k) :
    ∑ t ∈ Finset.range T, extCost (by omega) d c0 reqs t ≤
      ((k + 1 : ℕ) : ℝ) * workFn (by omega) d c0 reqs T X + cliqueWeight d c0 - cliqueWeight d X := by
  rcases exists_enum_config c0 with ⟨s, hs_inj, hs_img⟩
  let st := liftSeq hk2 d c0 reqs s hs_inj hs_img
  have htele : ((∑ t ∈ Finset.range T, extCost (by omega) d c0 reqs t : ℝ) : WithTop ℝ) +
      potential d (st 0).mat ≤ potential d (st T).mat := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, WithTop.coe_add]
      calc ((∑ t ∈ Finset.range T, extCost (by omega) d c0 reqs t : ℝ) : WithTop ℝ) +
            (extCost (by omega) d c0 reqs T : WithTop ℝ) + potential d (st 0).mat
          = (extCost (by omega) d c0 reqs T : WithTop ℝ) +
            (((∑ t ∈ Finset.range T, extCost (by omega) d c0 reqs t : ℝ) : WithTop ℝ) +
              potential d (st 0).mat) := by ac_rfl
        _ ≤ (extCost (by omega) d c0 reqs T : WithTop ℝ) + potential d (st T).mat :=
            add_le_add le_rfl ih
        _ ≤ potential d (st (T + 1)).mat :=
            potential_step_bound hk2 d c0 reqs s hs_inj hs_img T
  have hinit : potential d (st 0).mat = ((-cliqueWeight d c0 : ℝ) : WithTop ℝ) :=
    initial_potential_eq (by omega) d c0 reqs s hs_inj hs_img
  have hterm : potential d (st T).mat ≤
      ((((k + 1 : ℕ) : ℝ) * workFn (by omega) d c0 reqs T X - cliqueWeight d X : ℝ) : WithTop ℝ) :=
    terminal_bound d (workFn (by omega) d c0 reqs T) (st T).mat (st T).det_val X
  have hcomb : (((∑ t ∈ Finset.range T, extCost (by omega) d c0 reqs t) + (-cliqueWeight d c0) : ℝ) : WithTop ℝ) ≤
      ((((k + 1 : ℕ) : ℝ) * workFn (by omega) d c0 reqs T X - cliqueWeight d X : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_add, ← hinit]
    exact le_trans htele hterm
  have hreal := WithTop.coe_le_coe.mp hcomb
  linarith

omit [Fintype M] in
/-- Base case `k = 1`: for 1 server, `WFA(r_1, ..., r_T) + D(C_T, X) = w_T(X)` identically! -/
private lemma one_server_wfa_exact (d : MetricData M) (c0 : Config M 1) (reqs : ℕ → M)
    (W : WfaTrajectory (le_refl 1) d c0 reqs) :
    ∀ T (X : Config M 1),
      wfaCost W T + configDist d (W.cfg T) X = workFn (le_refl 1) d c0 reqs T X
  | 0, X => by simp [wfaCost, W.init, workFn]
  | T + 1, X => by
      have huniq : ∀ (A : Config M 1) {a : M}, a ∈ A.1 → A.1 = {a} := by
        intro A a ha
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => by
          by_contra hne
          have h2 : 2 ≤ A.1.card := by
            have hsub : ({a, b} : Finset M) ⊆ A.1 := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            calc 2 = ({a, b} : Finset M).card := (Finset.card_pair (Ne.symm hne)).symm
              _ ≤ A.1.card := Finset.card_le_card hsub
          have := A.2; omega⟩
      have hC_next : (W.cfg (T + 1)).1 = {reqs T} := huniq (W.cfg (T + 1)) (W.serves T)
      have hcost_succ : wfaCost W (T + 1) = wfaCost W T + configDist d (W.cfg T) (W.cfg (T + 1)) := by
        simp [wfaCost, Finset.sum_range_succ]
      rw [hcost_succ]
      by_cases hr : reqs T ∈ X.1
      · have hX_eq : X = W.cfg (T + 1) := Subtype.ext ((huniq X hr).trans hC_next.symm)
        rw [hX_eq, configDist_self, add_zero, workFn, workStep_of_mem (le_refl 1) d _ (W.serves T)]
        exact one_server_wfa_exact d c0 reqs W T (W.cfg (T + 1))
      · rcases Finset.card_eq_one.mp X.2 with ⟨x, hx_eq⟩
        have hx_mem : x ∈ X.1 := by rw [hx_eq]; exact Finset.mem_singleton_self x
        have hrepl : replaceConfig X hx_mem hr = W.cfg (T + 1) := by
          apply Subtype.ext
          rw [hC_next]; simp [replaceConfig, hx_eq]
        have hstep : workFn (le_refl 1) d c0 reqs (T + 1) X =
            workFn (le_refl 1) d c0 reqs T (W.cfg (T + 1)) + d.dist (reqs T) x := by
          rcases exists_mem_workStep (le_refl 1) d (workFn (le_refl 1) d c0 reqs T) hr with ⟨u, hu, heq⟩
          have hux : u = x := by rw [hx_eq] at hu; exact Finset.mem_singleton.mp hu
          subst hux
          change workStep (le_refl 1) d (workFn (le_refl 1) d c0 reqs T) (reqs T) X = _
          rw [heq, hrepl]
        have hdist : configDist d (W.cfg (T + 1)) X = d.dist (reqs T) x := by
          rw [configDist_symm, ← hrepl, configDist_replace d X hx_mem hr]
        rw [hstep, hdist, ← one_server_wfa_exact d c0 reqs W T (W.cfg (T + 1))]

/-- **Theorem `thm:finite` (eq. `eq:finite-WFA` of `arXiv:2609.15979`)**:
For every `k ≥ 1`, every finite pseudometric space `(M, d)`, every initial configuration `c0`,
every request sequence `reqs`, every WFA trajectory `W`, and every configuration `X` attaining
`w_T(X) ≤ w_T(C_T)` (in particular, any offline optimal configuration `X_T` minimizing `w_T`),
`WFA(r_1, ..., r_T) ≤ k * w_T(X) + cl(c0) - cl(X)`. -/
theorem wfa_sharp_bound {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (W : WfaTrajectory hk d c0 reqs) (T : ℕ)
    (X : Config M k) (hopt : workFn hk d c0 reqs T X ≤ workFn hk d c0 reqs T (W.cfg T)) :
    wfaCost W T ≤ (k : ℝ) * workFn hk d c0 reqs T X + cliqueWeight d c0 - cliqueWeight d X := by
  by_cases hk1 : k = 1
  · subst hk1
    have hex := one_server_wfa_exact d c0 reqs W T X
    have hnn := configDist_nonneg d (W.cfg T) X
    have hcl : cliqueWeight d X = 0 := by
      rcases Finset.card_eq_one.mp X.2 with ⟨x, hx⟩
      simp [cliqueWeight, hx, d.dist_self]
    have hcl0 : cliqueWeight d c0 = 0 := by
      rcases Finset.card_eq_one.mp c0.2 with ⟨x, hx⟩
      simp [cliqueWeight, hx, d.dist_self]
    rw [hcl, hcl0]; norm_num; linarith
  · have hk2 : 2 ≤ k := by omega
    have hacc := wfa_accounting W T
    have hext := extended_cost_theorem hk2 d c0 reqs T X
    push_cast at hext
    linarith

/-- **The $k$-Server Conjecture (`thm:main` of Coester–Koutsoupias–Zbysiński, `arXiv:2609.15979`)**:
On every finite pseudometric space `(M, d)` and for every `k ≥ 1`, initial configuration `c0`,
request sequence `reqs`, and WFA trajectory `W`, for every offline optimal configuration `X_T`
minimizing `w_T`,
`WFA_{c0}(r_1, ..., r_T) ≤ k * OPT_{c0}(r_1, ..., r_T) + cl(c0)`. -/
theorem k_server_conjecture {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (W : WfaTrajectory hk d c0 reqs) (T : ℕ)
    (X_T : Config M k) (hopt : ∀ Y : Config M k, workFn hk d c0 reqs T X_T ≤ workFn hk d c0 reqs T Y) :
    wfaCost W T ≤ (k : ℝ) * workFn hk d c0 reqs T X_T + cliqueWeight d c0 := by
  have hsharp := wfa_sharp_bound hk d c0 reqs W T X_T (hopt (W.cfg T))
  have hcl_nn := cliqueWeight_nonneg d X_T
  linarith

/-- For every `k ≥ 1`, finite pseudometric `(M, d)`, `c0`, `reqs`, a WFA trajectory always exists. -/
theorem exists_wfaTrajectory {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) :
    Nonempty (WfaTrajectory hk d c0 reqs) := by
  have hne_serving : ∀ r : M, ((Finset.univ : Finset (Config M k)).filter (fun Y => r ∈ Y.1)).Nonempty := by
    intro r
    by_cases hr : r ∈ c0.1
    · exact ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hr⟩⟩
    · have hne : c0.1.Nonempty := Finset.card_pos.mp (by rw [c0.2]; omega)
      rcases hne with ⟨u, hu⟩
      exact ⟨replaceConfig c0 hu hr,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self r _⟩⟩
  let stepFn : ℕ → Config M k → Config M k := fun t C =>
    Classical.choose (Finset.exists_min_image
      ((Finset.univ : Finset (Config M k)).filter (fun Y => reqs t ∈ Y.1))
      (fun Y => workFn hk d c0 reqs (t + 1) Y + configDist d C Y)
      (hne_serving (reqs t)))
  let cfg : ℕ → Config M k := fun t => Nat.rec c0 (fun n cur => stepFn n cur) t
  refine ⟨⟨cfg, rfl, ?_, ?_⟩⟩
  · intro t
    have hspec := Classical.choose_spec (Finset.exists_min_image
      ((Finset.univ : Finset (Config M k)).filter (fun Y => reqs t ∈ Y.1))
      (fun Y => workFn hk d c0 reqs (t + 1) Y + configDist d (cfg t) Y)
      (hne_serving (reqs t)))
    exact (Finset.mem_filter.mp hspec.1).2
  · intro t Y hrY
    have hspec := Classical.choose_spec (Finset.exists_min_image
      ((Finset.univ : Finset (Config M k)).filter (fun Z => reqs t ∈ Z.1))
      (fun Z => workFn hk d c0 reqs (t + 1) Z + configDist d (cfg t) Z)
      (hne_serving (reqs t)))
    exact hspec.2 Y (Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hrY⟩)

/-- **Unconditional $k$-Server Conjecture**: for every `k ≥ 1`, finite pseudometric `(M, d)`,
initial configuration `c0`, request sequence `reqs`, WFA trajectory `W`, horizon `T`, and
*every* configuration `X`, `WFA(r_1, ..., r_T) ≤ k * w_T(X) + cl(c0)`. -/
theorem k_server_conjecture_forall {k : ℕ} (hk : 1 ≤ k) (d : MetricData M)
    (c0 : Config M k) (reqs : ℕ → M) (W : WfaTrajectory hk d c0 reqs) (T : ℕ)
    (X : Config M k) :
    wfaCost W T ≤ (k : ℝ) * workFn hk d c0 reqs T X + cliqueWeight d c0 := by
  rcases Finset.exists_min_image (Finset.univ : Finset (Config M k))
      (workFn hk d c0 reqs T) ⟨c0, Finset.mem_univ c0⟩ with ⟨X_T, _, hopt⟩
  have hmain := k_server_conjecture hk d c0 reqs W T X_T (fun Y => hopt Y (Finset.mem_univ Y))
  have hle : workFn hk d c0 reqs T X_T ≤ workFn hk d c0 reqs T X := hopt X (Finset.mem_univ X)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

end MainTheorems

end KServer
