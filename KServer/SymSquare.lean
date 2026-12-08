import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Symmetric Square of Vectors and Matrices (`arXiv:2609.15979`, Section 3.1)

We define the symmetric square index type `Sym2Idx k`, the quadratic product `qprod`,
the induced matrix action `sym2Map A`, and prove Schläfli's identity:
`det (sym2Map A) = (det A) ^ (k + 1)` over any field `K` (`lem:symdet`).
-/

namespace KServer

open Matrix BigOperators

/-- Monomial basis indices `(i, j)` with `i ≤ j` for `Sym²(K^k)`. -/
abbrev Sym2Idx (k : ℕ) := { p : Fin k × Fin k // p.1 ≤ p.2 }

/-- Quadratic product `a * b` in `Sym²(R^k)` in the monomial basis `(eᵢ eⱼ)_{i ≤ j}`. -/
def qprod {R : Type*} [CommRing R] {k : ℕ} (a b : Fin k → R) : Sym2Idx k → R :=
  fun p => if p.1.1 = p.1.2 then a p.1.1 * b p.1.1 else a p.1.1 * b p.1.2 + a p.1.2 * b p.1.1

lemma qprod_comm {R : Type*} [CommRing R] {k : ℕ} (a b : Fin k → R) :
    qprod a b = qprod b a := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [qprod]
  split_ifs <;> ring

lemma qprod_smul_left {R : Type*} [CommRing R] {k : ℕ} (c : R) (a b : Fin k → R) :
    qprod (c • a) b = c • qprod a b := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [qprod, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma qprod_smul_right {R : Type*} [CommRing R] {k : ℕ} (c : R) (a b : Fin k → R) :
    qprod a (c • b) = c • qprod a b := by
  rw [qprod_comm, qprod_smul_left, qprod_comm]

lemma qprod_add_left {R : Type*} [CommRing R] {k : ℕ} (a₁ a₂ b : Fin k → R) :
    qprod (a₁ + a₂) b = qprod a₁ b + qprod a₂ b := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [qprod, Pi.add_apply]
  split_ifs <;> ring

lemma qprod_add_right {R : Type*} [CommRing R] {k : ℕ} (a b₁ b₂ : Fin k → R) :
    qprod a (b₁ + b₂) = qprod a b₁ + qprod a b₂ := by
  rw [qprod_comm, qprod_add_left, qprod_comm a b₁, qprod_comm a b₂]

lemma qprod_single_single {R : Type*} [CommRing R] {k : ℕ} {i j : Fin k} (hij : i ≤ j) :
    qprod (Pi.single i (1 : R)) (Pi.single j (1 : R)) = Pi.single (⟨(i, j), hij⟩ : Sym2Idx k) 1 := by
  ext ⟨⟨r, s⟩, hrs⟩
  simp only [qprod, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases hri : r = i <;> by_cases hsj : s = j
  · subst hri hsj
    split_ifs <;> simp_all
  · by_cases hsi : s = i <;> by_cases hrj : r = j
    · subst hsi hrj
      have : r = s := le_antisymm hrs hij
      subst this; exact (hsj rfl).elim
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · by_cases hsi : s = i <;> by_cases hrj : r = j
    · subst hsi hrj
      have : r = s := le_antisymm hrs hij
      subst this; exact (hri rfl).elim
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · by_cases hsi : s = i <;> by_cases hrj : r = j
    · subst hsi hrj
      have : r = s := le_antisymm hrs hij
      subst this; exact (hri rfl).elim
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- Pairing identity: summing a symmetric kernel against `qprod a b` over `Sym2Idx k` equals
the full double sum over `Fin k × Fin k`. -/
lemma sum_sym2Idx_mul_qprod {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → Fin k → R) (hf : ∀ i j, f i j = f j i) (a b : Fin k → R) :
    ∑ q : Sym2Idx k, f q.1.1 q.1.2 * qprod a b q =
      ∑ i : Fin k, ∑ j : Fin k, f i j * (a i * b j) := by
  have h1 : ∑ q : Sym2Idx k, f q.1.1 q.1.2 * qprod a b q =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≤ p.2),
        (if p.1 = p.2 then f p.1 p.1 * (a p.1 * b p.1)
         else f p.1 p.2 * (a p.1 * b p.2) + f p.2 p.1 * (a p.2 * b p.1)) := by
    rw [Finset.sum_filter]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Fin k × Fin k => p.1 ≤ p.2)]
    have hzero : ∑ p : { p : Fin k × Fin k // ¬ p.1 ≤ p.2 },
        (if p.1.1 ≤ p.1.2 then
          if p.1.1 = p.1.2 then f p.1.1 p.1.1 * (a p.1.1 * b p.1.1)
          else f p.1.1 p.1.2 * (a p.1.1 * b p.1.2) + f p.1.2 p.1.1 * (a p.1.2 * b p.1.1)
        else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => if_neg p.2
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ => ?_
    simp only [qprod, if_pos hij]
    split_ifs with h
    · subst h; ring
    · rw [hf j i]; ring
  rw [h1]
  have hsplit : (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≤ p.2) =
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2)) ∪
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)) := by
    ext ⟨i, j⟩
    simp [le_iff_eq_or_lt]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2))
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact ne_of_lt h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have heq_sum : ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2),
      (if p.1 = p.2 then f p.1 p.1 * (a p.1 * b p.1)
       else f p.1 p.2 * (a p.1 * b p.2) + f p.2 p.1 * (a p.2 * b p.1)) =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2),
        f p.1 p.2 * (a p.1 * b p.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpe : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    rw [if_pos hpe, hpe]
  have hlt_sum : ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      (if p.1 = p.2 then f p.1 p.1 * (a p.1 * b p.1)
       else f p.1 p.2 * (a p.1 * b p.2) + f p.2 p.1 * (a p.2 * b p.1)) =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
        f p.1 p.2 * (a p.1 * b p.2) +
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.2 < p.1),
        f p.1 p.2 * (a p.1 * b p.2) := by
    have hswap : ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.2 < p.1),
        f p.1 p.2 * (a p.1 * b p.2) =
        ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
          f p.2 p.1 * (a p.2 * b p.1) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p _; rfl
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    rw [if_neg hne]
  rw [heq_sum, hlt_sum]
  rw [← Fintype.sum_prod_type']
  have huniv : (Finset.univ : Finset (Fin k × Fin k)) =
      ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
       (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2))) ∪
      (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hdisj2 : Disjoint
      ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
       (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)))
      (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
    rw [Finset.disjoint_union_left]
    constructor <;> rw [Finset.disjoint_filter] <;> intro p _ h1 h2
    · exact ne_of_gt h2 h1
    · exact lt_asymm h1 h2
  conv_rhs => rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj]
  ring

/-- The induced linear map `Sym²(A)` on `Sym²(R^k)` as a matrix in the monomial basis. -/
def sym2Map {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    Matrix (Sym2Idx k) (Sym2Idx k) R :=
  Matrix.of fun p q => qprod (A.col q.1.1) (A.col q.1.2) p

lemma sym2Map_mulVec_qprod {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (a b : Fin k → R) :
    sym2Map A *ᵥ qprod a b = qprod (A *ᵥ a) (A *ᵥ b) := by
  ext ⟨⟨r, s⟩, hrs⟩
  simp only [mulVec, dotProduct, sym2Map, of_apply]
  let f : Fin k → Fin k → R := fun i j =>
    if r = s then A r i * A r j else A r i * A s j + A s i * A r j
  have hf : ∀ i j, f i j = f j i := by
    intro i j; dsimp [f]; split_ifs <;> ring
  have hq : ∀ q : Sym2Idx k, qprod (A.col q.1.1) (A.col q.1.2) ⟨(r, s), hrs⟩ = f q.1.1 q.1.2 := by
    intro q; simp [qprod, f, Matrix.col]
  simp_rw [hq]
  rw [sum_sym2Idx_mul_qprod f hf a b]
  simp only [qprod, mulVec, dotProduct, f]
  split_ifs with hrs_eq
  · subst hrs_eq
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma sym2Map_one {R : Type*} [CommRing R] {k : ℕ} :
    sym2Map (1 : Matrix (Fin k) (Fin k) R) = 1 := by
  ext p q
  have hcol : ∀ i : Fin k, (1 : Matrix (Fin k) (Fin k) R).col i = Pi.single i 1 := by
    intro i; ext r; simp [Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [sym2Map, of_apply, hcol, qprod_single_single q.2, Pi.single_apply, Matrix.one_apply]

lemma sym2Map_mul {R : Type*} [CommRing R] {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) R) :
    sym2Map (A * B) = sym2Map A * sym2Map B := by
  ext p q
  have h1 : (sym2Map (A * B) *ᵥ Pi.single q (1 : R)) p = (sym2Map (A * B)) p q := by
    simp [Matrix.mulVec_single]
  have h2 : ((sym2Map A * sym2Map B) *ᵥ Pi.single q (1 : R)) p = (sym2Map A * sym2Map B) p q := by
    simp [Matrix.mulVec_single]
  rw [← h1, ← h2]
  rw [← qprod_single_single q.2, ← Matrix.mulVec_mulVec]
  rw [sym2Map_mulVec_qprod, sym2Map_mulVec_qprod, sym2Map_mulVec_qprod]
  simp only [Matrix.mulVec_mulVec]

lemma sym2Map_diagonal {R : Type*} [CommRing R] {k : ℕ} (D : Fin k → R) :
    sym2Map (Matrix.diagonal D) = Matrix.diagonal (fun q : Sym2Idx k => D q.1.1 * D q.1.2) := by
  ext p q
  have hcol : ∀ t : Fin k, (Matrix.diagonal D).col t = D t • Pi.single t (1 : R) := by
    intro t; ext u
    by_cases h : t = u
    · subst h; simp [Matrix.col]
    · simp [Matrix.col, h, Ne.symm h]
  simp only [sym2Map, of_apply, hcol, qprod_smul_left, qprod_smul_right,
    qprod_single_single q.2, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; simp [mul_comm]
  · simp [h]

/-- Exact counting proof of `∏_{i ≤ j} (D i * D j) = (∏ i, D i) ^ (k + 1)` over any `CommMonoid`. -/
lemma prod_sym2Idx_mul_direct {R : Type*} [CommMonoid R] :
    ∀ {k : ℕ} (D : Fin k → R),
      ∏ q : Sym2Idx k, (D q.1.1 * D q.1.2) = (∏ i : Fin k, D i) ^ (k + 1)
  | 0, _ => by simp
  | k + 1, D => by
    let invF : Sym2Idx (k + 1) → (Unit ⊕ Fin k) ⊕ Sym2Idx k := fun ⟨(a, b), hab⟩ =>
      if ha : a = 0 then
        if hb : b = 0 then Sum.inl (Sum.inl ())
        else Sum.inl (Sum.inr (b.pred hb))
      else
        have hb : b ≠ 0 := by
          intro h0; subst h0
          exact ha (le_antisymm hab (Fin.zero_le a))
        Sum.inr ⟨(a.pred ha, b.pred hb), by
          rw [← Fin.succ_le_succ_iff, Fin.succ_pred, Fin.succ_pred]
          exact hab⟩
    let e : (Unit ⊕ Fin k) ⊕ Sym2Idx k ≃ Sym2Idx (k + 1) :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl ()) => ⟨(0, 0), le_rfl⟩
          | Sum.inl (Sum.inr j) => ⟨(0, j.succ), Fin.zero_le _⟩
          | Sum.inr ⟨(i, j), hij⟩ => ⟨(i.succ, j.succ), Fin.succ_le_succ_iff.mpr hij⟩
        invFun := invF
        left_inv := by
          rintro ((⟨⟩ | j) | ⟨⟨i, j⟩, hij⟩)
          · simp [invF]
          · simp [invF]
          · simp [invF]
        right_inv := by
          rintro ⟨⟨a, b⟩, hab⟩
          dsimp [invF]
          split_ifs with ha hb
          · subst ha hb; rfl
          · subst ha
            exact Subtype.ext (Prod.ext rfl (Fin.succ_pred b hb))
          · have hb : b ≠ 0 := by
              intro h0; subst h0
              exact ha (le_antisymm hab (Fin.zero_le a))
            exact Subtype.ext (Prod.ext (Fin.succ_pred a ha) (Fin.succ_pred b hb)) }
    rw [← Equiv.prod_comp e]
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fin.prod_univ_succ]
    dsimp [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_sym2Idx_mul_direct (fun i => D i.succ)]
    rw [mul_pow]
    have h0 : D 0 * D 0 * D 0 ^ k = D 0 ^ (k + 1 + 1) := by
      rw [pow_succ, pow_succ]; ac_rfl
    have h1 : (∏ i : Fin k, D i.succ) * (∏ i : Fin k, D i.succ) ^ (k + 1) =
        (∏ i : Fin k, D i.succ) ^ (k + 1 + 1) := by
      rw [← pow_succ']
    calc D 0 * D 0 * (D 0 ^ k * ∏ i : Fin k, D i.succ) * (∏ i : Fin k, D i.succ) ^ (k + 1)
        = (D 0 * D 0 * D 0 ^ k) * ((∏ i : Fin k, D i.succ) * (∏ i : Fin k, D i.succ) ^ (k + 1)) := by
          ac_rfl
      _ = D 0 ^ (k + 1 + 1) * (∏ i : Fin k, D i.succ) ^ (k + 1 + 1) := by rw [h0, h1]

/-- Auxiliary lemma: if a square matrix `M` has `1`s on the diagonal and every nonzero
off-diagonal entry `M p q` strictly decreases a `ℕ`-valued grading `deg p < deg q`,
then `M.det = 1`. -/
lemma det_eq_one_of_strict_deg {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (deg : α → ℕ)
    (hdiag : ∀ p, M p p = 1)
    (hoff : ∀ p q, p ≠ q → M p q ≠ 0 → deg p < deg q) :
    M.det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm α)]
  · simp [hdiag]
  · intro σ _ hσ
    suffices hprod : ∏ p : α, M (σ p) p = 0 by simp [hprod]
    by_contra hne
    have hall : ∀ p : α, M (σ p) p ≠ 0 := by
      intro p hp
      exact hne (Finset.prod_eq_zero (Finset.mem_univ p) hp)
    have hle : ∀ p : α, deg (σ p) ≤ deg p := by
      intro p
      by_cases hp : σ p = p
      · rw [hp]
      · exact le_of_lt (hoff (σ p) p hp (hall p))
    have hex : ∃ p : α, σ p ≠ p := by
      by_contra h
      exact hσ (Equiv.ext fun p => by by_contra hp; exact h ⟨p, hp⟩)
    rcases hex with ⟨p₀, hp₀⟩
    have hlt : ∑ p : α, deg (σ p) < ∑ p : α, deg p :=
      Finset.sum_lt_sum (fun p _ => hle p) ⟨p₀, Finset.mem_univ p₀, hoff (σ p₀) p₀ hp₀ (hall p₀)⟩
    have heq : ∑ p : α, deg (σ p) = ∑ p : α, deg p := Equiv.sum_comp σ deg
    omega
  · intro h; exact (h (Finset.mem_univ 1)).elim

lemma det_sym2Map_transvection {R : Type*} [CommRing R] {k : ℕ}
    (t : Matrix.TransvectionStruct (Fin k) R) :
    (sym2Map t.toMatrix).det = 1 := by
  let deg : Sym2Idx k → ℕ := fun p =>
    (if p.1.1 = t.j then 1 else 0) + (if p.1.2 = t.j then 1 else 0)
  have hcol : ∀ u : Fin k,
      t.toMatrix.col u =
        if u = t.j then Pi.single t.j (1 : R) + t.c • Pi.single t.i 1 else Pi.single u 1 := by
    intro u; ext r
    by_cases hu : u = t.j
    · subst hu
      by_cases hri : r = t.i
      · subst hri
        simp [Matrix.col, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
          Matrix.single, Matrix.one_apply, Pi.single_apply, t.hij]
      · by_cases hrj : r = t.j
        · subst hrj
          simp [Matrix.col, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
            Matrix.single, hri, Ne.symm hri]
        · simp [Matrix.col, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
            Matrix.single, hri, hrj, Ne.symm hri]
    · simp [Matrix.col, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
        Matrix.single, Matrix.one_apply, Pi.single_apply, hu, eq_comm]
  apply det_eq_one_of_strict_deg _ deg
  · -- Diagonal entries are 1
    intro ⟨⟨a, b⟩, hab⟩
    simp only [sym2Map, of_apply, hcol]
    have hne : t.i ≠ t.j := t.hij
    by_cases ha : a = t.j <;> by_cases hb : b = t.j
    · subst ha hb
      simp [qprod, hne.symm]
    · subst ha
      have hjb : t.j ≠ b := Ne.symm hb
      simp [qprod, hjb, hb, hne.symm]
    · subst hb
      have haj : a ≠ t.j := ha
      simp [qprod, haj, hne.symm]
    · simp only [ite_eq_right_iff.mpr (fun h => (ha h).elim),
        ite_eq_right_iff.mpr (fun h => (hb h).elim)]
      rw [qprod_single_single hab, Pi.single_eq_same]
  · -- Off-diagonal nonzero entries strictly decrease `deg`
    intro ⟨⟨r, s⟩, hrs⟩ ⟨⟨a, b⟩, hab⟩ hne hnz
    simp only [sym2Map, of_apply, hcol] at hnz
    dsimp [deg]
    have hij : t.i ≠ t.j := t.hij
    by_cases ha : a = t.j <;> by_cases hb : b = t.j
    · subst ha hb
      have hnotboth : ¬(r = t.j ∧ s = t.j) := by
        rintro ⟨rfl, rfl⟩; exact hne rfl
      by_cases hr : r = t.j <;> by_cases hs : s = t.j <;> simp_all
    · subst ha
      have hjb : t.j ≠ b := Ne.symm hb
      simp only [ite_true, ite_eq_right_iff.mpr (fun h => (hb h).elim),
        qprod_add_left, qprod_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnz
      have hzero1 : qprod (Pi.single t.j (1 : R)) (Pi.single b (1 : R)) ⟨(r, s), hrs⟩ = 0 := by
        rw [qprod_single_single hab, Pi.single_eq_of_ne hne]
      rw [hzero1, zero_add] at hnz
      have hnz2 : qprod (Pi.single t.i (1 : R)) (Pi.single b (1 : R)) ⟨(r, s), hrs⟩ ≠ 0 :=
        right_ne_zero_of_mul hnz
      have hrj : r ≠ t.j := by
        intro h; subst h
        apply hnz2
        simp [qprod, Pi.single_apply, hij.symm, hjb]
      have hsj : s ≠ t.j := by
        intro h; subst h
        apply hnz2
        simp [qprod, Pi.single_apply, hij.symm, hjb, hrj]
      simp [hrj, hsj, hb]
    · subst hb
      have haj : a ≠ t.j := ha
      have hja : t.j ≠ a := Ne.symm ha
      simp only [ite_eq_right_iff.mpr (fun h => (ha h).elim), ite_true,
        qprod_add_right, qprod_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnz
      have hzero1 : qprod (Pi.single a (1 : R)) (Pi.single t.j (1 : R)) ⟨(r, s), hrs⟩ = 0 := by
        rw [qprod_single_single hab, Pi.single_eq_of_ne hne]
      rw [hzero1, zero_add] at hnz
      have hnz2 : qprod (Pi.single a (1 : R)) (Pi.single t.i (1 : R)) ⟨(r, s), hrs⟩ ≠ 0 :=
        right_ne_zero_of_mul hnz
      have hrj : r ≠ t.j := by
        intro h; subst h
        apply hnz2
        simp [qprod, Pi.single_apply, hij.symm, hja]
      have hsj : s ≠ t.j := by
        intro h; subst h
        apply hnz2
        simp [qprod, Pi.single_apply, hij.symm, hja, hrj]
      simp [hrj, hsj, haj]
    · simp only [ite_eq_right_iff.mpr (fun h => (ha h).elim),
        ite_eq_right_iff.mpr (fun h => (hb h).elim)] at hnz
      rw [qprod_single_single hab, Pi.single_eq_of_ne hne] at hnz
      exact (hnz rfl).elim

/-- **Schläfli's Identity (`lem:symdet` of `arXiv:2609.15979`)**:
For every `k × k` matrix `A` over a field `K`, `det (Sym² A) = (det A)^(k + 1)`. -/
theorem det_sym2Map {K : Type*} [Field K] {k : ℕ} (A : Matrix (Fin k) (Fin k) K) :
    (sym2Map A).det = A.det ^ (k + 1) := by
  refine Matrix.diagonal_transvection_induction
    (fun M => (sym2Map M).det = M.det ^ (k + 1)) A ?_ ?_ ?_
  · intro D _
    rw [sym2Map_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, prod_sym2Idx_mul_direct]
  · intro t
    rw [det_sym2Map_transvection, Matrix.TransvectionStruct.det, one_pow]
  · intro X Y hX hY
    rw [sym2Map_mul, Matrix.det_mul, Matrix.det_mul, hX, hY, mul_pow]

end KServer
