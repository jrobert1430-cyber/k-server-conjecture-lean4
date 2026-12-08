import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Valued Field of Formal Hahn Series over Rational Functions (`arXiv:2609.15979`, Section 2.1–2.2)

We construct the valued field `ValField V = HahnSeries ℝ (FractionRing (MvPolynomial V ℚ))`,
its valuation `val := HahnSeries.orderTop`, subfields `UsesOnly S` of elements using only
variables in `S : Set V`, the fresh-coefficient non-cancellation lemma (`lem:fresh`), and
the initial matching determinant valuation identity (`eq:initial-lift`).
-/

namespace KServer

open BigOperators

/-- Coefficient field `𝔽 = ℚ(V)` of rational functions over `ℚ` in formal variables `V`. -/
abbrev CoeffField (V : Type*) := FractionRing (MvPolynomial V ℚ)

/-- Valued field `𝕂 = 𝔽⟦ℝ⟧` of Hahn series with real exponents and rational-function coefficients. -/
abbrev ValField (V : Type*) := HahnSeries ℝ (CoeffField V)

/-- Additive valuation `ν : ValField V → WithTop ℝ`, sending `0 ↦ ⊤` and `f ↦ min supp(f)`. -/
noncomputable def val {V : Type*} (x : ValField V) : WithTop ℝ := x.orderTop

/-- Formal power `z^a` in `ValField V`. -/
noncomputable def zpow {V : Type*} (a : ℝ) : ValField V := HahnSeries.single a 1

/-- Formal variable `v` in the coefficient field `𝔽`. -/
noncomputable def coeffVar {V : Type*} (v : V) : CoeffField V :=
  algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.X v)

/-- Formal variable `v` embedded in `ValField V` at exponent `0`. -/
noncomputable def var {V : Type*} (v : V) : ValField V := HahnSeries.single 0 (coeffVar v)

section ValuationRules

variable {V : Type*}

@[simp] lemma val_zero : val (0 : ValField V) = ⊤ := HahnSeries.orderTop_zero

@[simp] lemma val_one : val (1 : ValField V) = 0 := HahnSeries.orderTop_one

@[simp] lemma val_neg (x : ValField V) : val (-x) = val x := HahnSeries.orderTop_neg

lemma val_eq_top_iff {x : ValField V} : val x = ⊤ ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rw [val, HahnSeries.orderTop_of_ne_zero hx] at h
    exact WithTop.coe_ne_top h
  · rintro rfl; exact val_zero

lemma val_ne_top_iff {x : ValField V} : val x ≠ ⊤ ↔ x ≠ 0 :=
  not_congr val_eq_top_iff

lemma val_mul (x y : ValField V) : val (x * y) = val x + val y := by
  by_cases hx : x = 0
  · subst hx; simp [val]
  · by_cases hy : y = 0
    · subst hy; simp [val]
    · have hlc : x.leadingCoeff * y.leadingCoeff ≠ 0 :=
        mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hy)
      exact HahnSeries.orderTop_mul_of_ne_zero hlc

lemma val_add_ge (x y : ValField V) : min (val x) (val y) ≤ val (x + y) :=
  HahnSeries.min_orderTop_le_orderTop_add

lemma val_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ValField V) :
    s.inf (fun i => val (f i)) ≤ val (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    exact le_trans (min_le_min le_rfl ih) (val_add_ge _ _)

lemma val_sum_ge_of_forall {ι : Type*} {s : Finset ι} {f : ι → ValField V} {m : WithTop ℝ}
    (h : ∀ i ∈ s, m ≤ val (f i)) : m ≤ val (∑ i ∈ s, f i) :=
  le_trans (Finset.le_inf h) (val_sum_ge s f)

lemma val_prod {ι : Type*} (s : Finset ι) (f : ι → ValField V) :
    val (∏ i ∈ s, f i) = ∑ i ∈ s, val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, val_mul, ih]

lemma val_pow (x : ValField V) (n : ℕ) : val (x ^ n) = n • val x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, val_mul, ih, succ_nsmul]

lemma val_intCast_units (u : ℤˣ) : val ((u : ℤ) : ValField V) = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma val_zpow (a : ℝ) : val (zpow (V := V) a) = (a : WithTop ℝ) :=
  HahnSeries.orderTop_single one_ne_zero

lemma zpow_ne_zero (a : ℝ) : zpow (V := V) a ≠ 0 := by
  intro h
  have := congrArg val h
  rw [val_zpow, val_zero] at this
  exact WithTop.coe_ne_top this

lemma zpow_add (a b : ℝ) : zpow (V := V) (a + b) = zpow a * zpow b := by
  simp [zpow, HahnSeries.single_mul_single]

lemma zpow_zero : zpow (V := V) 0 = 1 := by
  simp [zpow, HahnSeries.single_zero_one]

lemma coeffVar_ne_zero (v : V) : coeffVar v ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial V ℚ) (CoeffField V)
  have hx : (MvPolynomial.X v : MvPolynomial V ℚ) = 0 := hinj (by simpa [coeffVar] using h)
  exact MvPolynomial.X_ne_zero v hx

lemma val_var (v : V) : val (var v) = 0 :=
  HahnSeries.orderTop_single (coeffVar_ne_zero v)

lemma var_mul_zpow_mul_coeff (v : V) (a : ℝ) (f : ValField V) (m : ℝ) :
    (var v * zpow a * f).coeff m = coeffVar v * f.coeff (m - a) := by
  have h1 : var v * zpow a = HahnSeries.single a (coeffVar v) := by
    simp [var, zpow, HahnSeries.single_mul_single]
  rw [h1]
  exact HahnSeries.coeff_single_mul

end ValuationRules

section FreshVariables

variable {V : Type*}

/-- Canonical embedding `FractionRing (MvPolynomial S ℚ) →+* CoeffField V`. -/
noncomputable def coeffSubfieldMap (S : Set V) :
    FractionRing (MvPolynomial S ℚ) →+* CoeffField V :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial V ℚ) (CoeffField V)).comp
    (MvPolynomial.rename (Subtype.val : S → V)).toRingHom)
    ((IsFractionRing.injective (MvPolynomial V ℚ) (CoeffField V)).comp
      (MvPolynomial.rename_injective Subtype.val Subtype.val_injective))

/-- Subfield of `𝔽 = ℚ(V)` consisting of rational functions using only variables in `S`. -/
noncomputable def CoeffSubfield (S : Set V) : Subfield (CoeffField V) :=
  (coeffSubfieldMap S).fieldRange

lemma coeffVar_mem_coeffSubfield {S : Set V} {v : V} (hv : v ∈ S) :
    coeffVar v ∈ CoeffSubfield S := by
  refine ⟨algebraMap (MvPolynomial S ℚ) (FractionRing (MvPolynomial S ℚ)) (MvPolynomial.X ⟨v, hv⟩), ?_⟩
  simp [coeffSubfieldMap, coeffVar]

lemma exists_rename_div_of_mem_coeffSubfield {S : Set V} {c : CoeffField V}
    (hc : c ∈ CoeffSubfield S) :
    ∃ (p q : MvPolynomial S ℚ), q ≠ 0 ∧
      c * algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val q) =
        algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val p) := by
  rcases hc with ⟨y, rfl⟩
  rcases IsFractionRing.div_surjective (A := MvPolynomial S ℚ) y with ⟨p, q, hq, rfl⟩
  refine ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, ?_⟩
  have hq0 : algebraMap (MvPolynomial S ℚ) (FractionRing (MvPolynomial S ℚ)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hq)
  rw [map_div₀]
  simp only [coeffSubfieldMap, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  have hq0' : algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val q) ≠ 0 := by
    apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    apply (map_ne_zero_iff _ (MvPolynomial.rename_injective Subtype.val Subtype.val_injective)).mpr
    exact mem_nonZeroDivisors_iff_ne_zero.mp hq
  exact div_mul_cancel₀ _ hq0'

lemma coeff_rename_eq_zero_of_not_mem {S : Set V} (P : MvPolynomial S ℚ)
    {m : V →₀ ℕ} {v : V} (hv : v ∉ S) (hm : m v ≠ 0) :
    (MvPolynomial.rename Subtype.val P).coeff m = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have h0 : (Finsupp.mapDomain Subtype.val d) v = 0 := by
        rw [Finsupp.mapDomain_notin_range]
        rintro ⟨⟨w, hw⟩, rfl⟩
        exact hv hw
      rw [h] at h0
      exact hm h0
    · rfl
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, add_zero]

/-- Fresh variables `η i ∉ S` are linearly independent over `CoeffSubfield S`. -/
lemma sum_coeffVar_mul_ne_zero {ι : Type*} {S : Set V} (I : Finset ι) (hI : I.Nonempty)
    (η : ι → V) (hη_inj : Set.InjOn η I) (hη_fresh : ∀ i ∈ I, η i ∉ S)
    (c : ι → CoeffField V) (hc_mem : ∀ i ∈ I, c i ∈ CoeffSubfield S) (hc_ne : ∀ i ∈ I, c i ≠ 0) :
    ∑ i ∈ I, coeffVar (η i) * c i ≠ 0 := by
  classical
  -- Write each c i = rename p_i / rename q_i with q_i ≠ 0, p_i ≠ 0
  have hex : ∀ i : I, ∃ (p q : MvPolynomial S ℚ), q ≠ 0 ∧ p ≠ 0 ∧
      c i.1 * algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val q) =
        algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val p) := by
    intro ⟨i, hi⟩
    rcases exists_rename_div_of_mem_coeffSubfield (hc_mem i hi) with ⟨p, q, hq, heq⟩
    have hp : p ≠ 0 := by
      intro hp0; subst hp0
      simp only [map_zero] at heq
      have hq' : algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val q) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ Subtype.val_injective)).mpr hq)
      exact hc_ne i hi ((mul_eq_zero.mp heq).resolve_right hq')
    exact ⟨p, q, hq, hp, heq⟩
  choose p q hq hp heq using hex
  intro hsum
  -- Clear denominators by multiplying by Q = ∏ j : I, rename (q j)
  let emb : MvPolynomial S ℚ →+* MvPolynomial V ℚ := (MvPolynomial.rename (Subtype.val : S → V)).toRingHom
  let toF : MvPolynomial V ℚ →+* CoeffField V := algebraMap (MvPolynomial V ℚ) (CoeffField V)
  let Q : MvPolynomial S ℚ := ∏ j : I, q j
  have hclear : toF (∑ i : I, MvPolynomial.X (η i.1) *
      emb (p i * ∏ j ∈ Finset.univ.erase i, q j)) = 0 := by
    have hmul : (∑ i ∈ I, coeffVar (η i) * c i) * toF (emb Q) = 0 := by rw [hsum, zero_mul]
    rw [Finset.sum_mul, ← Finset.sum_coe_sort] at hmul
    rw [map_sum]
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hQ : Q = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    rw [hQ, map_mul, map_mul, map_mul, map_mul, map_mul]
    dsimp only [coeffVar, toF, emb]
    calc algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.X (η i.1)) *
          (algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val (p i)) *
           algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val (∏ j ∈ Finset.univ.erase i, q j)))
        = algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.X (η i.1)) *
          ((c i.1 * algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val (q i))) *
           algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val (∏ j ∈ Finset.univ.erase i, q j))) := by
          rw [heq i]
      _ = algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.X (η i.1)) * c i.1 *
          (algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val (q i)) *
           algebraMap (MvPolynomial V ℚ) (CoeffField V) (MvPolynomial.rename Subtype.val (∏ j ∈ Finset.univ.erase i, q j))) := by
          ring
  have hpoly : ∑ i : I, MvPolynomial.X (η i.1) *
      emb (p i * ∏ j ∈ Finset.univ.erase i, q j) = 0 :=
    IsFractionRing.injective (MvPolynomial V ℚ) (CoeffField V) (by simpa [toF] using hclear)
  -- Pick i₀ ∈ I and a monomial m in the support of P i₀ = emb (p i₀ * ∏_{j ≠ i₀} q j)
  rcases hI with ⟨i₀_val, hi₀⟩
  let i₀ : I := ⟨i₀_val, hi₀⟩
  let P : I → MvPolynomial S ℚ := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
  have hP0 : P i₀ ≠ 0 :=
    mul_ne_zero (hp i₀) (Finset.prod_ne_zero_iff.mpr fun j _ => hq j)
  have hemb0 : emb (P i₀) ≠ 0 :=
    (map_ne_zero_iff emb (MvPolynomial.rename_injective _ Subtype.val_injective)).mpr hP0
  rcases MvPolynomial.support_nonempty.mpr hemb0 with ⟨m, hm⟩
  have hm_nz : (emb (P i₀)).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  -- Evaluate the coefficient of `m + single (η i₀) 1` in `hpoly`
  have hcoeff := congrArg (fun p : MvPolynomial V ℚ => p.coeff (m + Finsupp.single (η i₀.1) 1)) hpoly
  simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  -- For i ≠ i₀, the term has coefficient 0; for i = i₀, it has coefficient (emb (P i₀)).coeff m ≠ 0!
  have hterm : ∀ i : I,
      (MvPolynomial.X (η i.1) * emb (P i)).coeff (m + Finsupp.single (η i₀.1) 1) =
        if i = i₀ then (emb (P i₀)).coeff m else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl, mul_comm, MvPolynomial.coeff_mul_X]
    · rw [if_neg hi]
      have hne_eta : η i.1 ≠ η i₀.1 := fun h => hi (Subtype.ext (hη_inj i.2 i₀.2 h))
      have hm_eta : m (η i.1) = 0 := by
        by_contra hnz
        exact hm_nz (coeff_rename_eq_zero_of_not_mem (P i₀) (hη_fresh i.1 i.2) hnz)
      have htot : (m + Finsupp.single (η i₀.1) (1 : ℕ) : V →₀ ℕ) (η i.1) = 0 := by
        rw [Finsupp.add_apply, hm_eta, Finsupp.single_eq_of_ne hne_eta, zero_add]
      rw [mul_comm, MvPolynomial.coeff_mul_X']
      split_ifs with hmem
      · exfalso
        exact Finsupp.mem_support_iff.mp hmem htot
      · rfl
  have hsum_eq : ∑ i : I, (MvPolynomial.X (η i.1) * emb (P i)).coeff (m + Finsupp.single (η i₀.1) 1) =
      (emb (P i₀)).coeff m := by
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq', if_pos (Finset.mem_univ i₀)]
  rw [hsum_eq] at hcoeff
  exact hm_nz hcoeff

/-- Ring hom lifting a ring hom `f : R →+* S` to `HahnSeries ℝ R →+* HahnSeries ℝ S`. -/
noncomputable def hahnMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    HahnSeries ℝ R →+* HahnSeries ℝ S where
  toFun x := x.map f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_zero' := by ext a; simp [HahnSeries.map]
  map_add' x y := by
    ext a
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_add]
    exact map_add f (x.coeff a) (y.coeff a)
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

/-- Subfield of `ValField V` of Hahn series whose coefficients all lie in `CoeffSubfield S`. -/
noncomputable def UsesOnly (S : Set V) : Subfield (ValField V) :=
  (hahnMapRingHom (CoeffSubfield S).subtype).fieldRange

lemma mem_usesOnly_iff {S : Set V} {x : ValField V} :
    x ∈ UsesOnly S ↔ ∀ a : ℝ, x.coeff a ∈ CoeffSubfield S := by
  constructor
  · rintro ⟨y, rfl⟩ a
    change ((y.coeff a : CoeffSubfield S) : CoeffField V) ∈ CoeffSubfield S
    exact (y.coeff a).2
  · intro h
    let y : HahnSeries ℝ (CoeffSubfield S) :=
      { coeff := fun a => ⟨x.coeff a, h a⟩
        isPWO_support' := by
          convert x.isPWO_support' using 1
          ext a
          simp [Function.mem_support, Subtype.ext_iff] }
    refine ⟨y, ?_⟩
    ext a
    change ((y.coeff a : CoeffSubfield S) : CoeffField V) = x.coeff a
    rfl

lemma leadingCoeff_mem_of_usesOnly {S : Set V} {x : ValField V} (hx : x ∈ UsesOnly S) :
    x.leadingCoeff ∈ CoeffSubfield S := by
  rw [HahnSeries.leadingCoeff_eq]
  exact (mem_usesOnly_iff.mp hx) x.order

lemma zpow_mem_usesOnly (S : Set V) (a : ℝ) : zpow (V := V) a ∈ UsesOnly S := by
  rw [mem_usesOnly_iff]
  intro b
  simp only [zpow, HahnSeries.coeff_single]
  split_ifs
  · exact one_mem (CoeffSubfield S)
  · exact zero_mem (CoeffSubfield S)

lemma var_mem_usesOnly {S : Set V} {v : V} (hv : v ∈ S) : var v ∈ UsesOnly S := by
  rw [mem_usesOnly_iff]
  intro b
  simp only [var, HahnSeries.coeff_single]
  split_ifs
  · exact coeffVar_mem_coeffSubfield hv
  · exact zero_mem (CoeffSubfield S)

lemma usesOnly_mono {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) : UsesOnly S₁ ≤ UsesOnly S₂ := by
  intro x hx
  rw [mem_usesOnly_iff] at hx ⊢
  intro a
  rcases hx a with ⟨y, hy⟩
  rw [← hy]
  -- Map through `MvPolynomial.rename (Set.inclusion h)`
  let inc : FractionRing (MvPolynomial S₁ ℚ) →+* FractionRing (MvPolynomial S₂ ℚ) :=
    IsFractionRing.lift (g := (algebraMap (MvPolynomial S₂ ℚ) (FractionRing (MvPolynomial S₂ ℚ))).comp
      (MvPolynomial.rename (Set.inclusion h)).toRingHom)
      ((IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _ (Set.inclusion_injective h)))
  refine ⟨inc y, ?_⟩
  have hcomp : (coeffSubfieldMap S₂).comp inc = coeffSubfieldMap S₁ := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial S₁ ℚ)
    intro p
    simp only [RingHom.comp_apply, inc, coeffSubfieldMap, IsFractionRing.lift_algebraMap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    rfl
  exact congrArg (fun φ => φ y) hcomp

/-- **Lemma `lem:fresh` (`arXiv:2609.15979`)**: Fresh independent coefficient variables prevent
leading-term cancellation in a linear combination of `z^{a_i} f_i`. -/
theorem val_sum_fresh {ι : Type*} {S : Set V} (s : Finset ι)
    (η : ι → V) (hη_inj : Set.InjOn η s) (hη_fresh : ∀ i ∈ s, η i ∉ S)
    (a : ι → ℝ) (f : ι → ValField V) (hf : ∀ i ∈ s, f i ∈ UsesOnly S) :
    val (∑ i ∈ s, var (η i) * zpow (a i) * f i) =
      s.inf (fun i => (a i : WithTop ℝ) + val (f i)) := by
  classical
  apply le_antisymm
  · -- Upper bound `val (∑ ...) ≤ s.inf (...)`
    cases hinf : s.inf (fun i => (a i : WithTop ℝ) + val (f i)) with
    | top => exact le_top
    | coe m =>
      -- Let I be the nonempty set of indices attaining the minimum m
      let I := s.filter (fun i => (a i : WithTop ℝ) + val (f i) = (m : WithTop ℝ))
      have hI_nonempty : I.Nonempty := by
        have hne_s : s.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.inf_empty] at hinf
          exact WithTop.top_ne_coe hinf
        rcases Finset.exists_mem_eq_inf s hne_s (fun i => (a i : WithTop ℝ) + val (f i)) with
          ⟨i₀, hi₀, hi₀_eq⟩
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀_eq.symm.trans hinf⟩⟩
      -- Show the coefficient of the sum at exponent m is nonzero
      let g := ∑ i ∈ s, var (η i) * zpow (a i) * f i
      have hcoeff_m : g.coeff m = ∑ i ∈ I, coeffVar (η i) * (f i).leadingCoeff := by
        dsimp only [g]
        have hcsum : (∑ i ∈ s, var (η i) * zpow (a i) * f i).coeff m =
            ∑ i ∈ s, (var (η i) * zpow (a i) * f i).coeff m := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert x t hx ih => simp [Finset.sum_insert hx, ih]
        rw [hcsum]
        have hsum_split : ∑ i ∈ s, (var (η i) * zpow (a i) * f i).coeff m =
            ∑ i ∈ I, (var (η i) * zpow (a i) * f i).coeff m := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi_s hi_notI
          rw [var_mul_zpow_mul_coeff]
          have hge : (m : WithTop ℝ) ≤ (a i : WithTop ℝ) + val (f i) := by
            rw [← hinf]; exact Finset.inf_le hi_s
          have hne_m : (a i : WithTop ℝ) + val (f i) ≠ (m : WithTop ℝ) := by
            intro heq; exact hi_notI (Finset.mem_filter.mpr ⟨hi_s, heq⟩)
          have hlt : (m : WithTop ℝ) < (a i : WithTop ℝ) + val (f i) :=
            lt_of_le_of_ne hge hne_m.symm
          have hzero : (f i).coeff (m - a i) = 0 := by
            by_contra hnz
            have hle_ord : val (f i) ≤ ((m - a i : ℝ) : WithTop ℝ) :=
              HahnSeries.orderTop_le_of_coeff_ne_zero hnz
            have hle_add : (a i : WithTop ℝ) + val (f i) ≤ (m : WithTop ℝ) := by
              calc (a i : WithTop ℝ) + val (f i)
                  ≤ (a i : WithTop ℝ) + ((m - a i : ℝ) : WithTop ℝ) := add_le_add le_rfl hle_ord
                _ = ((a i + (m - a i) : ℝ) : WithTop ℝ) := by norm_cast
                _ = (m : WithTop ℝ) := by ring_nf
            exact not_lt_of_ge hle_add hlt
          rw [hzero, mul_zero]
        rw [hsum_split]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [var_mul_zpow_mul_coeff]
        have heq_m : (a i : WithTop ℝ) + val (f i) = (m : WithTop ℝ) := (Finset.mem_filter.mp hi).2
        have hf_ne : f i ≠ 0 := by
          intro h0
          rw [h0, val_zero, add_top] at heq_m
          exact WithTop.top_ne_coe heq_m
        have hord_eq : (f i).order = m - a i := by
          have h1 : val (f i) = ((f i).order : WithTop ℝ) := by
            rw [val, HahnSeries.orderTop_of_ne_zero hf_ne, HahnSeries.order_of_ne hf_ne]
          rw [h1] at heq_m
          have h2 : a i + (f i).order = m := WithTop.coe_inj.mp (by simpa [WithTop.coe_add] using heq_m)
          linarith
        rw [← hord_eq, ← HahnSeries.leadingCoeff_eq]
      have hnz : g.coeff m ≠ 0 := by
        rw [hcoeff_m]
        apply sum_coeffVar_mul_ne_zero I hI_nonempty η
          (hη_inj.mono (Finset.filter_subset _ _))
          (fun i hi => hη_fresh i (Finset.mem_filter.mp hi).1)
          (fun i => (f i).leadingCoeff)
          (fun i hi => leadingCoeff_mem_of_usesOnly (hf i (Finset.mem_filter.mp hi).1))
          (fun i hi => by
            have heq_m : (a i : WithTop ℝ) + val (f i) = (m : WithTop ℝ) := (Finset.mem_filter.mp hi).2
            have hf_ne : f i ≠ 0 := by
              intro h0; rw [h0, val_zero, add_top] at heq_m; exact WithTop.top_ne_coe heq_m
            exact HahnSeries.leadingCoeff_ne_zero.mpr hf_ne)
      exact HahnSeries.orderTop_le_of_coeff_ne_zero hnz
  · -- Lower bound `s.inf (...) ≤ val (∑ ...)`
    refine val_sum_ge_of_forall fun i hi => ?_
    calc s.inf (fun j => (a j : WithTop ℝ) + val (f j))
        ≤ (a i : WithTop ℝ) + val (f i) := Finset.inf_le hi
      _ = val (var (η i) * zpow (a i) * f i) := by
          rw [val_mul, val_mul, val_var, val_zpow, zero_add]

/-- **Initial matching determinant valuation (`eq:initial-lift` of `arXiv:2609.15979`)**:
For injective `x : Fin k → M` and injective variable map `γ : Fin k × M → V`,
the determinant of `(var (γ (i, x j)) * zpow (d (s i) (x j)))` has valuation
equal to the minimum matching cost `min_{σ ∈ S_k} ∑ i, d (s i) (x (σ i))`. -/
theorem val_initial_det {M : Type*} {k : ℕ}
    (d : M → M → ℝ) (s x : Fin k → M) (hx : Function.Injective x)
    (γ : Fin k × M → V) (hγ : Function.Injective γ) :
    val (Matrix.of fun i j : Fin k => var (γ (i, x j)) * zpow (d (s i) (x j))).det =
      Finset.univ.inf (fun σ : Equiv.Perm (Fin k) =>
        ((∑ i : Fin k, d (s i) (x (σ i)) : ℝ) : WithTop ℝ)) := by
  classical
  let A : Matrix (Fin k) (Fin k) (ValField V) :=
    Matrix.of fun i j => var (γ (i, x j)) * zpow (d (s i) (x j))
  -- Expand det A = ∑ σ, sign σ * (∏ i, var (γ (i, x (σ i)))) * zpow (∑ i, d (s i) (x (σ i)))
  have hdet_eq : A.det = ∑ σ : Equiv.Perm (Fin k),
      HahnSeries.single (∑ i : Fin k, d (s i) (x (σ i)))
        (((Equiv.Perm.sign σ : ℤ) : CoeffField V) * ∏ i : Fin k, coeffVar (γ (i, x (σ i)))) := by
    rw [Matrix.det_apply]
    -- Reindex by σ⁻¹ so A (σ i) i becomes A i (σ i)
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, zsmul_eq_mul]
    have hprod : ∏ i : Fin k, A (σ⁻¹ i) i =
        ∏ i : Fin k, A i (σ i) := by
      rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hprod]
    have hsingle_prod : ∏ i : Fin k, A i (σ i) =
        HahnSeries.single (∑ i : Fin k, d (s i) (x (σ i))) (∏ i : Fin k, coeffVar (γ (i, x (σ i)))) := by
      have hterm : ∀ i : Fin k, A i (σ i) = HahnSeries.single (d (s i) (x (σ i))) (coeffVar (γ (i, x (σ i)))) := by
        intro i; simp [A, var, zpow, HahnSeries.single_mul_single]
      simp_rw [hterm]
      clear hterm hprod
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [HahnSeries.single_zero_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
          HahnSeries.single_mul_single]
    rw [hsingle_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h]
  apply le_antisymm
  · -- Upper bound: pick σ₀ minimizing the matching cost and show coeff at m is nonzero
    have hne : (Finset.univ : Finset (Equiv.Perm (Fin k))).Nonempty := ⟨1, Finset.mem_univ 1⟩
    rcases Finset.exists_mem_eq_inf Finset.univ hne
      (fun σ : Equiv.Perm (Fin k) => ((∑ i : Fin k, d (s i) (x (σ i)) : ℝ) : WithTop ℝ)) with
      ⟨σ₀, _, hσ₀⟩
    let m : ℝ := ∑ i : Fin k, d (s i) (x (σ₀ i))
    rw [hσ₀]
    apply HahnSeries.orderTop_le_of_coeff_ne_zero
    rw [hdet_eq]
    have hcsum : (∑ σ : Equiv.Perm (Fin k),
        HahnSeries.single (∑ i : Fin k, d (s i) (x (σ i)))
          (((Equiv.Perm.sign σ : ℤ) : CoeffField V) *
            ∏ i : Fin k, coeffVar (γ (i, x (σ i))))).coeff m =
        ∑ σ : Equiv.Perm (Fin k),
          (HahnSeries.single (∑ i : Fin k, d (s i) (x (σ i)))
            (((Equiv.Perm.sign σ : ℤ) : CoeffField V) *
              ∏ i : Fin k, coeffVar (γ (i, x (σ i))))).coeff m := by
      induction (Finset.univ : Finset (Equiv.Perm (Fin k))) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hcsum]
    -- Lift the coefficient at m to MvPolynomial V ℚ
    let I := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
      (fun σ => ∑ i : Fin k, d (s i) (x (σ i)) = m)
    let P : MvPolynomial V ℚ := ∑ σ ∈ I,
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • ∏ i : Fin k, MvPolynomial.X (γ (i, x (σ i)))
    have hcoeff_eq : ∑ σ : Equiv.Perm (Fin k),
        (HahnSeries.single (∑ i : Fin k, d (s i) (x (σ i)))
          (((Equiv.Perm.sign σ : ℤ) : CoeffField V) *
            ∏ i : Fin k, coeffVar (γ (i, x (σ i))))).coeff m =
        algebraMap (MvPolynomial V ℚ) (CoeffField V) P := by
      simp_rw [HahnSeries.coeff_single, eq_comm (a := m)]
      rw [← Finset.sum_filter]
      dsimp only [P, I]
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Algebra.smul_def, map_mul, map_prod]
      simp [coeffVar]
    rw [hcoeff_eq]
    apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    -- Show P ≠ 0 by evaluating at the monomial of σ₀
    intro hP0
    let mon : Equiv.Perm (Fin k) → (V →₀ ℕ) :=
      fun σ => ∑ i : Fin k, Finsupp.single (γ (i, x (σ i))) 1
    have hmon_prod : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (MvPolynomial.X (γ (i, x (σ i))) : MvPolynomial V ℚ) =
          MvPolynomial.monomial (mon σ) 1 := by
      intro σ
      dsimp only [mon]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul, one_mul]
    have hmon_inj : Function.Injective mon := by
      intro σ₁ σ₂ heq
      ext i
      have hval := congrArg (fun f : V →₀ ℕ => f (γ (i, x (σ₁ i)))) heq
      have hfs : ∀ (f : Fin k → V →₀ ℕ) (v : V), (∑ j, f j) v = ∑ j, f j v := fun f v => by
        simpa using map_sum (Finsupp.applyAddHom (M := ℕ) v) f Finset.univ
      have h1 : mon σ₁ (γ (i, x (σ₁ i))) = 1 := by
        dsimp only [mon]
        rw [hfs, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [Finsupp.single_eq_of_ne]
          intro h; exact hji (congrArg Prod.fst (hγ h)).symm
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [h1] at hval
      -- So some j has γ (j, x (σ₂ j)) = γ (i, x (σ₁ i)), forcing j = i and x (σ₂ i) = x (σ₁ i)
      dsimp only [mon] at hval
      rw [hfs] at hval
      have hne0 : (∑ j : Fin k, (Finsupp.single (γ (j, x (σ₂ j))) (1 : ℕ)) (γ (i, x (σ₁ i)))) ≠ 0 := by
        omega
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne0 with ⟨j, _, hj⟩
      have hpair : γ (j, x (σ₂ j)) = γ (i, x (σ₁ i)) := by
        by_contra hne
        exact hj (Finsupp.single_eq_of_ne (Ne.symm hne))
      have hpair' := hγ hpair
      have hji : j = i := congrArg Prod.fst hpair'
      subst hji
      exact congrArg Fin.val (hx (congrArg Prod.snd hpair').symm)
    have hcoeff0 := congrArg (fun p : MvPolynomial V ℚ => p.coeff (mon σ₀)) hP0
    dsimp only [P] at hcoeff0
    rw [MvPolynomial.coeff_sum] at hcoeff0
    have hzero0 : (0 : MvPolynomial V ℚ).coeff (mon σ₀) = 0 := by simp
    rw [hzero0] at hcoeff0
    have hσ₀_mem : σ₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single σ₀] at hcoeff0
    · rw [hmon_prod, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl,
        smul_eq_mul, mul_one] at hcoeff0
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h] at hcoeff0
    · intro σ _ hσ
      rw [hmon_prod, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hσ (hmon_inj h)), smul_zero]
    · intro h; exact (h hσ₀_mem).elim
  · -- Lower bound: every permutation term has valuation ≥ inf
    rw [hdet_eq]
    refine val_sum_ge_of_forall fun σ _ => ?_
    have hprod_ne : ∏ i : Fin k, coeffVar (γ (i, x (σ i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => coeffVar_ne_zero _
    have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : CoeffField V) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc Finset.univ.inf (fun τ : Equiv.Perm (Fin k) =>
            ((∑ i : Fin k, d (s i) (x (τ i)) : ℝ) : WithTop ℝ))
        ≤ ((∑ i : Fin k, d (s i) (x (σ i)) : ℝ) : WithTop ℝ) :=
          Finset.inf_le (Finset.mem_univ σ)
      _ = val (HahnSeries.single (∑ i : Fin k, d (s i) (x (σ i)))
            (((Equiv.Perm.sign σ : ℤ) : CoeffField V) *
              ∏ i : Fin k, coeffVar (γ (i, x (σ i))))) := by
          exact (HahnSeries.orderTop_single (mul_ne_zero hsign_ne hprod_ne)).symm

end FreshVariables

end KServer
