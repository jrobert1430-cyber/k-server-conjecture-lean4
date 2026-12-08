import KServer.ValuedField
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Minimum Valuations of Maximal Minors (`arXiv:2609.15979`, Section 3.2)

We define `mu G` as the minimum valuation of a maximal minor of a matrix `G : Matrix α ι (ValField V)`,
and prove all three rules of `lem:minor-rules` plus block-triangular determinant valuation.
-/

namespace KServer

open Matrix BigOperators

/-- Minimum valuation of a maximal minor of `G : Matrix α ι (ValField V)`.
Dependent column selections have determinant `0` and valuation `⊤`, so they do not affect the infimum. -/
noncomputable def mu {V α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (G : Matrix α ι (ValField V)) : WithTop ℝ :=
  Finset.univ.inf fun (f : α → ι) => val (G.submatrix id f).det

section BasicProperties

variable {V α α' ι ι' : Type*}
variable [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] [Fintype ι] [Fintype ι']

lemma mu_le_val_det (G : Matrix α ι (ValField V)) (f : α → ι) :
    mu G ≤ val (G.submatrix id f).det :=
  Finset.inf_le (Finset.mem_univ f)

lemma le_mu_iff {G : Matrix α ι (ValField V)} {m : WithTop ℝ} :
    m ≤ mu G ↔ ∀ f : α → ι, m ≤ val (G.submatrix id f).det := by
  simp [mu]

lemma exists_eq_mu_of_ne_top {G : Matrix α ι (ValField V)} (h : mu G ≠ ⊤) :
    ∃ f : α → ι, val (G.submatrix id f).det = mu G := by
  have hne : (Finset.univ : Finset (α → ι)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply h
    simp [mu, hempty]
  rcases Finset.exists_mem_eq_inf Finset.univ hne (fun f : α → ι => val (G.submatrix id f).det) with
    ⟨f, _, hf⟩
  exact ⟨f, hf.symm⟩

lemma exists_eq_mu [Nonempty (α → ι)] (G : Matrix α ι (ValField V)) :
    ∃ f : α → ι, val (G.submatrix id f).det = mu G := by
  rcases Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun f : α → ι => val (G.submatrix id f).det) with ⟨f, _, hf⟩
  exact ⟨f, hf.symm⟩

/-- Reindexing rows by an equivalence preserves `mu`. -/
lemma mu_submatrix_row_equiv (e : α' ≃ α) (G : Matrix α ι (ValField V)) :
    mu (G.submatrix e id) = mu G := by
  apply le_antisymm
  · rw [le_mu_iff]
    intro f
    have hsub : (G.submatrix e id).submatrix id (f ∘ e) = (G.submatrix id f).submatrix e e := rfl
    calc mu (G.submatrix e id)
        ≤ val ((G.submatrix e id).submatrix id (f ∘ e)).det := mu_le_val_det _ _
      _ = val ((G.submatrix id f).submatrix e e).det := by rw [hsub]
      _ = val (G.submatrix id f).det := by rw [Matrix.det_submatrix_equiv_self]
  · rw [le_mu_iff]
    intro f'
    have hsub : (G.submatrix id (f' ∘ e.symm)).submatrix e e = (G.submatrix e id).submatrix id f' := by
      ext i j; simp
    calc mu G
        ≤ val (G.submatrix id (f' ∘ e.symm)).det := mu_le_val_det _ _
      _ = val ((G.submatrix id (f' ∘ e.symm)).submatrix e e).det := by
          rw [Matrix.det_submatrix_equiv_self]
      _ = val ((G.submatrix e id).submatrix id f').det := by rw [hsub]

/-- Reindexing columns by a surjection preserves `mu`. -/
lemma mu_submatrix_col_surj (g : ι' → ι) (hg : Function.Surjective g)
    (G : Matrix α ι (ValField V)) :
    mu (G.submatrix id g) = mu G := by
  apply le_antisymm
  · rw [le_mu_iff]
    intro f
    choose f' hf' using fun a => hg (f a)
    have hsub : (G.submatrix id g).submatrix id f' = G.submatrix id f := by
      ext a b; simp [hf']
    calc mu (G.submatrix id g)
        ≤ val ((G.submatrix id g).submatrix id f').det := mu_le_val_det _ _
      _ = val (G.submatrix id f).det := by rw [hsub]
  · rw [le_mu_iff]
    intro f'
    exact mu_le_val_det G (g ∘ f')

/-- **Rule 1 (`lem:minor-rules` (1))**: Left multiplication by an invertible matrix shifts `mu`
by `val (det A)`. -/
theorem mu_mul_left (A : Matrix α α (ValField V))
    (G : Matrix α ι (ValField V)) :
    mu (A * G) = val A.det + mu G := by
  have hsub : ∀ f : α → ι, (A * G).submatrix id f = A * G.submatrix id f := by
    intro f; ext i j; simp [Matrix.mul_apply]
  apply le_antisymm
  · cases hmu : mu G with
    | top => rw [add_top]; exact le_top
    | coe m =>
      rcases exists_eq_mu_of_ne_top (G := G) (by rw [hmu]; exact WithTop.coe_ne_top) with ⟨f, hf⟩
      calc mu (A * G)
          ≤ val ((A * G).submatrix id f).det := mu_le_val_det _ f
        _ = val A.det + val (G.submatrix id f).det := by rw [hsub, Matrix.det_mul, val_mul]
        _ = val A.det + (m : WithTop ℝ) := by rw [hf, hmu]
  · rw [le_mu_iff]
    intro f
    rw [hsub, Matrix.det_mul, val_mul]
    exact add_le_add le_rfl (mu_le_val_det G f)

/-- Multilinear column expansion of `det (G * C)`:
`det (G * C) = ∑ g : α → ι, (∏ a, C (g a) a) * det (G.submatrix id g)`. -/
lemma det_mul_col_expand {R : Type*} [CommRing R]
    (G : Matrix α ι R) (C : Matrix ι α R) :
    (G * C).det = ∑ g : α → ι, (∏ a : α, C (g a) a) * (G.submatrix id g).det := by
  rw [Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm α,
      ∏ a : α, (G * C) (σ a) a =
        ∑ g : α → ι, (∏ a : α, G (σ a) (g a)) * (∏ a : α, C (g a) a) := by
    intro σ
    simp_rw [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [h1, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, id_eq]
  ring

/-- **Rule 2 (`lem:minor-rules` (2))**: If `F = G * C` where every entry of `C` has nonnegative
valuation, then `mu G ≤ mu F`. -/
theorem mu_le_of_nonneg_comb (G : Matrix α ι (ValField V)) (F : Matrix α ι' (ValField V))
    (C : Matrix ι ι' (ValField V)) (hFC : F = G * C)
    (hC : ∀ i j, (0 : WithTop ℝ) ≤ val (C i j)) :
    mu G ≤ mu F := by
  rw [le_mu_iff]
  intro f
  have hsub : F.submatrix id f = G * C.submatrix id f := by
    rw [hFC]; ext i j; simp [Matrix.mul_apply]
  rw [hsub, det_mul_col_expand]
  refine val_sum_ge_of_forall fun g _ => ?_
  rw [val_mul, val_prod]
  have hnonneg : (0 : WithTop ℝ) ≤ ∑ a : α, val (C (g a) (f a)) := by
    have hsum : (∑ a : α, (0 : WithTop ℝ)) ≤ ∑ a : α, val (C (g a) (f a)) :=
      Finset.sum_le_sum fun a _ => hC (g a) (f a)
    simpa using hsum
  calc mu G = 0 + mu G := (zero_add _).symm
    _ ≤ (∑ a : α, val (C (g a) (f a))) + val (G.submatrix id g).det :=
        add_le_add hnonneg (mu_le_val_det G g)

/-- Columnwise form of Rule 2: if each column of `F` is a linear combination of columns of `G`
with coefficients of nonnegative valuation, then `mu G ≤ mu F`. -/
theorem mu_le_of_col_comb (G : Matrix α ι (ValField V)) (F : Matrix α ι' (ValField V))
    (h : ∀ j : ι', ∃ c : ι → ValField V,
      (∀ i, (0 : WithTop ℝ) ≤ val (c i)) ∧ ∀ a, F a j = ∑ i : ι, G a i * c i) :
    mu G ≤ mu F := by
  choose c hc_val hc_eq using h
  refine mu_le_of_nonneg_comb G F (Matrix.of fun i j => c j i) ?_ (fun i j => hc_val j i)
  ext a j
  simp [Matrix.mul_apply, hc_eq]

/-- Block upper-triangular determinant valuation. -/
lemma val_det_fromBlocks_zero₂₁ {α₁ α₂ : Type*} [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂]
    (U : Matrix α₁ α₁ (ValField V)) (B : Matrix α₁ α₂ (ValField V))
    (W : Matrix α₂ α₂ (ValField V)) :
    val (Matrix.fromBlocks U B 0 W).det = val U.det + val W.det := by
  rw [Matrix.det_fromBlocks_zero₂₁, val_mul]

/-- **Rule 3 (`lem:minor-rules` (3))**: For a block-diagonal matrix `fromBlocks G₁ 0 0 G₂`,
`mu (fromBlocks G₁ 0 0 G₂) = mu G₁ + mu G₂`. -/
theorem mu_fromBlocks_zero {α₁ α₂ ι₁ ι₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype ι₁] [Fintype ι₂]
    (G₁ : Matrix α₁ ι₁ (ValField V)) (G₂ : Matrix α₂ ι₂ (ValField V)) :
    mu (Matrix.fromBlocks G₁ 0 0 G₂) = mu G₁ + mu G₂ := by
  apply le_antisymm
  · -- Upper bound: combine optimal column selections f₁ and f₂ via Sum.map
    cases h1 : mu G₁ with
    | top => simp [top_add]
    | coe m₁ =>
      cases h2 : mu G₂ with
      | top => simp [add_top]
      | coe m₂ =>
        rcases exists_eq_mu_of_ne_top (G := G₁) (by rw [h1]; exact WithTop.coe_ne_top) with ⟨f₁, hf₁⟩
        rcases exists_eq_mu_of_ne_top (G := G₂) (by rw [h2]; exact WithTop.coe_ne_top) with ⟨f₂, hf₂⟩
        have hsub : (Matrix.fromBlocks G₁ 0 0 G₂).submatrix id (Sum.map f₁ f₂) =
            Matrix.fromBlocks (G₁.submatrix id f₁) 0 0 (G₂.submatrix id f₂) := by
          ext (a₁ | a₂) (b₁ | b₂) <;> simp
        calc mu (Matrix.fromBlocks G₁ 0 0 G₂)
            ≤ val ((Matrix.fromBlocks G₁ 0 0 G₂).submatrix id (Sum.map f₁ f₂)).det :=
              mu_le_val_det _ _
          _ = val (Matrix.fromBlocks (G₁.submatrix id f₁) 0 0 (G₂.submatrix id f₂)).det := by
              rw [hsub]
          _ = val (G₁.submatrix id f₁).det + val (G₂.submatrix id f₂).det :=
              val_det_fromBlocks_zero₂₁ _ _ _
          _ = (m₁ : WithTop ℝ) + (m₂ : WithTop ℝ) := by rw [hf₁, hf₂, h1, h2]
  · -- Lower bound: any nonzero maximal minor has a nonzero Leibniz permutation σ,
    -- which forces σ⁻¹ to align left columns with α₁ and right columns with α₂!
    rw [le_mu_iff]
    intro f
    let M : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (ValField V) :=
      (Matrix.fromBlocks G₁ 0 0 G₂).submatrix id f
    by_cases hdet : M.det = 0
    · rw [hdet, val_zero]; exact le_top
    · -- Extract a permutation σ with nonzero Leibniz product ∏ x, M (σ x) x ≠ 0
      have hex : ∃ σ : Equiv.Perm (α₁ ⊕ α₂), ∏ x, M (σ x) x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hdet
        rw [Matrix.det_apply]
        exact Finset.sum_eq_zero fun σ _ => by rw [hall σ, Units.smul_def, zsmul_eq_mul, mul_zero]
      rcases hex with ⟨σ, hσ⟩
      have hnz : ∀ x : α₁ ⊕ α₂, M (σ x) x ≠ 0 := fun x hx =>
        hσ (Finset.prod_eq_zero (Finset.mem_univ x) hx)
      -- For every a₁ : α₁, f (σ.symm (Sum.inl a₁)) must be Sum.inl _
      have hleft : ∀ a₁ : α₁, ∃ j₁ : ι₁, f (σ.symm (Sum.inl a₁)) = Sum.inl j₁ := by
        intro a₁
        have h := hnz (σ.symm (Sum.inl a₁))
        rw [Equiv.apply_symm_apply] at h
        cases hf : f (σ.symm (Sum.inl a₁)) with
        | inl j₁ => exact ⟨j₁, rfl⟩
        | inr j₂ =>
          exfalso; apply h
          simp [M, hf]
      -- For every a₂ : α₂, f (σ.symm (Sum.inr a₂)) must be Sum.inr _
      have hright : ∀ a₂ : α₂, ∃ j₂ : ι₂, f (σ.symm (Sum.inr a₂)) = Sum.inr j₂ := by
        intro a₂
        have h := hnz (σ.symm (Sum.inr a₂))
        rw [Equiv.apply_symm_apply] at h
        cases hf : f (σ.symm (Sum.inr a₂)) with
        | inl j₁ =>
          exfalso; apply h
          simp [M, hf]
        | inr j₂ => exact ⟨j₂, rfl⟩
      choose f₁ hf₁ using hleft
      choose f₂ hf₂ using hright
      -- Reorder columns of M by σ.symm to make it block diagonal
      have hperm : M.submatrix id (⇑σ.symm) =
          Matrix.fromBlocks (G₁.submatrix id f₁) 0 0 (G₂.submatrix id f₂) := by
        ext (a₁ | a₂) (b₁ | b₂)
        · simp [M, hf₁]
        · simp [M, hf₂]
        · simp [M, hf₁]
        · simp [M, hf₂]
      have hdet_perm : val (M.submatrix id (⇑σ.symm)).det = val M.det := by
        rw [Matrix.det_permute', val_mul, val_intCast_units, zero_add]
      rw [← hdet_perm, hperm, val_det_fromBlocks_zero₂₁]
      exact add_le_add (mu_le_val_det G₁ f₁) (mu_le_val_det G₂ f₂)

end BasicProperties

end KServer
