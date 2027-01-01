module

public import SymPlGH.Paper.EmbeddingOfList
public import SymPlGH.Decision.Run.SheetProg
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

attribute [local simp] Function.swap

/-!
# Whether a list is a code is decided (Lemma 45.4)

A *code* (Section 39.2) is a list with the format of a code (`IsCodeFormat`) whose coordinates of
`1` and multiplication table are those of a basis `e₁, …, eₙ` of a number field: a field `K` of
degree `n` over `ℚ` with a basis `b` such that `bᵢ bⱼ = ∑ₗ cᵢⱼˡ bₗ` and `∑ₗ uₗ bₗ = 1`
(`IsFieldTable`, `IsCode`). The rational numbers are read from their codes `(a, d)` as `a / d`.

## The algebra

For a table `c` let `Cⱼ` be the matrix with entries `Cⱼ(i, l) = cᵢⱼˡ` and, for a vector `s`,
`B(s) = ∑ⱼ sⱼ Cⱼ` (`combMat`); with `sⱼ = r tʲ` this is the matrix of the multiplication by
`r a_t`, `a_t = ∑ⱼ tʲ eⱼ`, in the row convention. The identities of the text say that the product
`eᵢ eⱼ = ∑ₗ cᵢⱼˡ eₗ` is commutative and associative with the unit `u` (`TableIdentities`).

* `identities_of_isFieldTable`: the table of a field satisfies the identities.
* `isFieldTable_of_irreducible`: if the identities hold and the characteristic polynomial of some
  `B(s)` is irreducible over `ℚ`, the table is that of a field: the matrices `Cᵢ` span a
  commutative algebra of dimension at most `n` which contains the field `ℚ[B(s)]` of degree `n`.
* `exists_irreducible_of_isFieldTable`: at the table of a field the characteristic polynomial of
  `B(r t^·)` is irreducible for some `t ≤ (n - 1) C(n, 2)`; two of the `n` embeddings agree at
  `a_t` for at most `n - 1` values of `t`, for each of the `C(n, 2)` pairs of embeddings.
* `exists_character_of_irreducible`, `irreducible_of_character`: the exact test of one candidate
  `t`. A character `ε` (a solution of `∑ₗ uₗ εₗ = 1`, `εᵢ εⱼ = ∑ₗ cᵢⱼˡ εₗ`) gives an eigenvector of
  `B(s)` with the eigenvalue `z = ∑ⱼ sⱼ εⱼ`. When `B(s)` has integer entries of absolute sum at
  most `M`, the roots of the minimal polynomial of `z` have modulus at most `M` (Gershgorin), so
  its coefficients are at most `(2M)ⁿ`; the characteristic polynomial is irreducible exactly when
  no monic integer polynomial of degree less than `n` with such coefficients vanishes at `z`.

## The function

`codeTest` checks the format, the identities in cleared integer form, and then, for each
`t ≤ (n - 1) C(n, 2)`, decides with the real solver whether the embedding equations together with
the nonvanishing of every `z^d + b_{d-1} z^{d-1} + ⋯ + b_0`, `1 ≤ d < n`, `|bᵢ| ≤ (2M)ⁿ`, have a
solution (`candidateAtoms`).

* `codeTest_computable`: the function is computable.
* `codeTest_eq_true_iff`: its value is `true` exactly at the codes.
* `codeTest_eq_true_iff_of_format`: on a list with the format of a code it is `true` exactly when
  the identities hold and one of the `(n - 1) C(n, 2) + 1` polynomials `charPoly c t` of degree `n`
  is irreducible over `ℚ`.
* `lemma_45_4`: the lemma.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.CodeTest

open Polynomial Module
open scoped Matrix

/-! ### Tables -/

section Tables

variable {n : ℕ} (tab : Fin n → Fin n → Fin n → ℚ) (u : Fin n → ℚ)

/-- **The identities** between the multiplication table and the coordinates of `1`: the product
`eᵢ eⱼ = ∑ₗ cᵢⱼˡ eₗ` is commutative and associative, and `∑ᵢ uᵢ eᵢ` is its unit. -/
structure TableIdentities : Prop where
  comm : ∀ i j l, tab i j l = tab j i l
  assoc : ∀ i j k s, ∑ l, tab i j l * tab l k s = ∑ l, tab j k l * tab i l s
  unit : ∀ j l, ∑ i, u i * tab i j l = if j = l then 1 else 0

/-- **The table of a number field**: a field of degree `n` over `ℚ` with a basis `b` such that
`bᵢ bⱼ = ∑ₗ cᵢⱼˡ bₗ` and `∑ₗ uₗ bₗ = 1`. -/
def IsFieldTable : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (b : Basis (Fin n) ℚ K),
    (∀ i j, b i * b j = ∑ l, tab i j l • b l) ∧ ∑ l, u l • b l = 1

/-- The matrix `Cⱼ(i, l) = cᵢⱼˡ` of the multiplication by `eⱼ`. -/
def tabMat (j : Fin n) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i l => tab i j l

/-- `B(s) = ∑ⱼ sⱼ Cⱼ`. -/
def combMat (s : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ j, s j • tabMat tab j

theorem combMat_apply (s : Fin n → ℚ) (i l : Fin n) :
    combMat tab s i l = ∑ j, s j * tab i j l := by
  simp [combMat, tabMat, Matrix.sum_apply]

variable {tab u}

/-- In a basis with a multiplication table, the coordinates of a product of basis vectors are the
table. -/
theorem repr_mul_basis {K : Type} [Field K] [Algebra ℚ K] {b : Basis (Fin n) ℚ K}
    (hb : ∀ i j, b i * b j = ∑ l, tab i j l • b l) (i j l : Fin n) :
    b.repr (b i * b j) l = tab i j l := by
  rw [hb, b.repr_sum_self]

/-- **The table of a field satisfies the identities.** -/
theorem identities_of_isFieldTable (h : IsFieldTable tab u) : TableIdentities tab u := by
  obtain ⟨K, _, _, b, hb, hu⟩ := h
  refine ⟨fun i j l => ?_, fun i j k s => ?_, fun j l => ?_⟩
  · rw [← repr_mul_basis hb, ← repr_mul_basis hb, mul_comm]
  · have e : (b i * b j) * b k = b i * (b j * b k) := mul_assoc _ _ _
    have lhs : b.repr ((b i * b j) * b k) s = ∑ l, tab i j l * tab l k s := by
      rw [hb i j, Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul]
      rw [Finset.sum_apply']
      simp [repr_mul_basis hb]
    have rhs : b.repr (b i * (b j * b k)) s = ∑ l, tab j k l * tab i l s := by
      rw [hb j k, Finset.mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul]
      rw [Finset.sum_apply']
      simp [repr_mul_basis hb]
    rw [← lhs, ← rhs, e]
  · have e : b j = (∑ i, u i • b i) * b j := by rw [hu, one_mul]
    have := congrArg (fun x => b.repr x l) e
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul] at this
    rw [Finset.sum_apply'] at this
    simp only [Finsupp.smul_apply, smul_eq_mul, repr_mul_basis hb, b.repr_self,
      Finsupp.single_apply] at this
    rw [← this]
    simp only [eq_comm]

variable (tab u)

theorem tabMat_mul (hid : TableIdentities tab u) (i j : Fin n) :
    tabMat tab i * tabMat tab j = ∑ l, tab i j l • tabMat tab l := by
  ext a m
  simp only [Matrix.mul_apply, tabMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact hid.assoc a i j m

theorem sum_tabMat_unit (hid : TableIdentities tab u) : ∑ l, u l • tabMat tab l = 1 := by
  ext j m
  simp only [Matrix.sum_apply, Matrix.smul_apply, tabMat, Matrix.of_apply, smul_eq_mul,
    Matrix.one_apply]
  rw [← hid.unit j m]
  exact Finset.sum_congr rfl fun l _ => by rw [hid.comm j l m]

/-- The span of the matrices `Cⱼ`. -/
def tabSpan : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) := Submodule.span ℚ (Set.range (tabMat tab))

theorem one_mem_tabSpan (hid : TableIdentities tab u) : (1 : Matrix (Fin n) (Fin n) ℚ) ∈ tabSpan tab := by
  rw [← sum_tabMat_unit tab u hid]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem mul_mem_tabSpan (hid : TableIdentities tab u) {x y : Matrix (Fin n) (Fin n) ℚ}
    (hx : x ∈ tabSpan tab) (hy : y ∈ tabSpan tab) : x * y ∈ tabSpan tab := by
  have h : tabSpan tab * tabSpan tab ≤ tabSpan tab := by
    rw [tabSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    show tabMat tab i * tabMat tab j ∈ _
    rw [tabMat_mul tab u hid]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact h (Submodule.mul_mem_mul hx hy)

/-- The algebra spanned by the matrices `Cⱼ`. -/
def tabAlg (hid : TableIdentities tab u) : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  (tabSpan tab).toSubalgebra (one_mem_tabSpan tab u hid)
    (fun _ _ hx hy => mul_mem_tabSpan tab u hid hx hy)

theorem tabSpan_comm (hid : TableIdentities tab u) {x y : Matrix (Fin n) (Fin n) ℚ}
    (hx : x ∈ tabSpan tab) (hy : y ∈ tabSpan tab) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hy
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tabMat_mul tab u hid, tabMat_mul tab u hid, mul_comm (c j) (a i)]
  simp only [hid.comm j i]

theorem combMat_mem (s : Fin n → ℚ) : combMat tab s ∈ tabSpan tab :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A table with an irreducible characteristic polynomial of `B(s)` has `0 < n`. -/
theorem pos_of_irreducible {s : Fin n → ℚ} (hirr : Irreducible (combMat tab s).charpoly) :
    0 < n := by
  by_contra h0
  have : (combMat tab s).charpoly.natDegree = 0 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  apply hirr.not_isUnit
  rw [Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _) this]
  exact isUnit_one

/-- **The identities and an irreducible characteristic polynomial give a field.** -/
theorem isFieldTable_of_irreducible (hid : TableIdentities tab u) (s : Fin n → ℚ)
    (hirr : Irreducible (combMat tab s).charpoly) : IsFieldTable tab u := by
  set B := combMat tab s with hBdef
  set f := B.charpoly with hfdef
  have hdeg : f.natDegree = n := by rw [hfdef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hn : 0 < n := pos_of_irreducible tab hirr
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hf0 : f ≠ 0 := hirr.ne_zero
  let : CommRing (tabAlg tab u hid) :=
    { (tabAlg tab u hid).toRing with
      mul_comm := fun x y => Subtype.ext (tabSpan_comm tab u hid x.2 y.2) }
  let S := tabAlg tab u hid
  let Bs : S := ⟨B, combMat_mem tab s⟩
  have haeval : aeval Bs f = 0 := by
    apply Subtype.val_injective
    have h := Polynomial.aeval_algHom_apply S.val Bs f
    change S.val (aeval Bs f) = 0
    rw [← h]
    exact Matrix.aeval_self_charpoly B
  have hroot : f.eval₂ (Algebra.ofId ℚ S) Bs = 0 := haeval
  let ψ : AdjoinRoot f →ₐ[ℚ] S := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ S) Bs hroot
  have : Nontrivial S := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hinj : Function.Injective ψ := (ψ : AdjoinRoot f →+* S).injective
  have hfin : finrank ℚ (AdjoinRoot f) = n := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have hS : finrank ℚ S ≤ n := by
    have : finrank ℚ S = finrank ℚ (tabSpan tab) := rfl
    exact this.le.trans ((finrank_range_le_card (R := ℚ) (tabMat tab)).trans (by simp))
  have hsurj : Function.Surjective ψ := by
    have hr : LinearMap.range ψ.toLinearMap = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hge := Submodule.finrank_le (LinearMap.range ψ.toLinearMap)
      rw [LinearMap.finrank_range_of_inj hinj, hfin] at hge ⊢
      omega
    intro y
    have : y ∈ LinearMap.range ψ.toLinearMap := hr ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx⟩
  let C : Fin n → S := fun i => ⟨tabMat tab i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hCmul : ∀ i j, C i * C j = ∑ l, tab i j l • C l := fun i j => Subtype.ext (by
    change tabMat tab i * tabMat tab j = ((∑ l, tab i j l • C l : S) : Matrix (Fin n) (Fin n) ℚ)
    rw [tabMat_mul tab u hid, AddSubmonoidClass.coe_finsetSum]
    rfl)
  have hCunit : ∑ l, u l • C l = 1 := Subtype.ext (by
    change ((∑ l, u l • C l : S) : Matrix (Fin n) (Fin n) ℚ) = 1
    rw [AddSubmonoidClass.coe_finsetSum, ← sum_tabMat_unit tab u hid]
    rfl)
  choose b hb using fun i => hsurj (C i)
  have hprod : ∀ i j, b i * b j = ∑ l, tab i j l • b l := fun i j => hinj (by
    rw [map_mul, hb, hb, hCmul, map_sum]
    simp only [map_smul, hb])
  have hunit : ∑ l, u l • b l = 1 := hinj (by
    rw [map_sum, map_one, ← hCunit]
    simp only [map_smul, hb])
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    intro x _
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1
      (show (ψ x : Matrix (Fin n) (Fin n) ℚ) ∈ tabSpan tab from (ψ x).2)
    have : ψ x = ψ (∑ i, a i • b i) := Subtype.ext (by
      rw [← ha, map_sum, AddSubmonoidClass.coe_finsetSum]
      simp only [map_smul, hb]
      rfl)
    rw [hinj this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let basis := basisOfTopLeSpanOfCardEqFinrank b htop (by rw [Fintype.card_fin, hfin])
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, basis, ?_, ?_⟩
  · intro i j
    simp only [basis, coe_basisOfTopLeSpanOfCardEqFinrank]
    exact hprod i j
  · simp only [basis, coe_basisOfTopLeSpanOfCardEqFinrank]
    exact hunit

end Tables

/-! ### One candidate -/

section Candidate

variable {n : ℕ} {tab : Fin n → Fin n → Fin n → ℚ} {u : Fin n → ℚ}

/-- In a field with a multiplication table, the matrix of the multiplication by
`x = ∑ⱼ sⱼ bⱼ` is the transpose of `B(s)`. -/
theorem leftMulMatrix_eq_transpose {K : Type} [Field K] [Algebra ℚ K] {b : Basis (Fin n) ℚ K}
    (hb : ∀ i j, b i * b j = ∑ l, tab i j l • b l) (hid : TableIdentities tab u)
    (s : Fin n → ℚ) :
    Algebra.leftMulMatrix b (∑ j, s j • b j) = (combMat tab s)ᵀ := by
  ext i l
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.transpose_apply, combMat_apply, Finset.sum_mul,
    map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, repr_mul_basis hb, smul_eq_mul,
    hid.comm j l i]

/-- `x = ∑ⱼ sⱼ bⱼ` is a root of the characteristic polynomial of `B(s)`. -/
theorem aeval_charpoly_combMat {K : Type} [Field K] [Algebra ℚ K] {b : Basis (Fin n) ℚ K}
    (hb : ∀ i j, b i * b j = ∑ l, tab i j l • b l) (hid : TableIdentities tab u)
    (s : Fin n → ℚ) : aeval (∑ j, s j • b j) (combMat tab s).charpoly = 0 := by
  apply Algebra.leftMulMatrix_injective b
  rw [← Polynomial.aeval_algHom_apply, map_zero, leftMulMatrix_eq_transpose hb hid,
    ← Matrix.charpoly_transpose]
  exact Matrix.aeval_self_charpoly _

/-- A monic polynomial `X^d + ∑_{i<d} fᵢ Xⁱ` with rational coefficients. -/
def lowPoly (d : ℕ) (f : ℕ → ℚ) : ℚ[X] := X ^ d + ∑ i ∈ Finset.range d, C (f i) * X ^ i

theorem lowPoly_monic (d : ℕ) (f : ℕ → ℚ) : (lowPoly d f).Monic := by
  unfold lowPoly
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  refine monic_X_pow_add ?_
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi => ?_
  refine (degree_C_mul_X_pow_le i (f i)).trans_lt ?_
  exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi)

theorem lowPoly_natDegree (d : ℕ) (f : ℕ → ℚ) : (lowPoly d f).natDegree = d := by
  unfold lowPoly
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi => ?_
  refine (degree_C_mul_X_pow_le i (f i)).trans_lt ?_
  exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi)

theorem aeval_lowPoly {A : Type} [CommRing A] [Algebra ℚ A] (z : A) (d : ℕ) (f : ℕ → ℚ) :
    aeval z (lowPoly d f) = z ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ A (f i) * z ^ i := by
  simp [lowPoly, map_sum]

/-- **Completeness for one candidate.** At the table of a field, if the characteristic polynomial
of `B(s)` is irreducible, there is a character `ε` at which `z = ∑ⱼ sⱼ εⱼ` is a root of no monic
rational polynomial of degree less than `n`. -/
theorem exists_character_of_irreducible (h : IsFieldTable tab u) {s : Fin n → ℚ}
    (hirr : Irreducible (combMat tab s).charpoly) :
    ∃ ε : Fin n → ℂ, (∑ l, (u l : ℂ) * ε l = 1) ∧
      (∀ i j, ε i * ε j = ∑ l, (tab i j l : ℂ) * ε l) ∧
      ∀ d < n, ∀ f : ℕ → ℚ, (∑ j, (s j : ℂ) * ε j) ^ d +
        ∑ i ∈ Finset.range d, (f i : ℂ) * (∑ j, (s j : ℂ) * ε j) ^ i ≠ 0 := by
  have hid := identities_of_isFieldTable h
  obtain ⟨K, _, _, b, hb, hu⟩ := h
  have hn := pos_of_irreducible tab hirr
  have : FiniteDimensional ℚ K := Module.Finite.of_basis b
  classical
  have : Nonempty (K →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, AlgHom.card, Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact hn
  obtain ⟨σ⟩ := this
  set x := ∑ j, s j • b j with hx
  have hmin : (combMat tab s).charpoly = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic hirr (aeval_charpoly_combMat hb hid s)
      (Matrix.charpoly_monic _)
  have hσmin : minpoly ℚ (σ x) = (combMat tab s).charpoly := by
    rw [minpoly.algHom_eq σ σ.injective, hmin]
  have hz : σ x = ∑ j, (s j : ℂ) * σ (b j) := by
    rw [hx, map_sum]
    simp [Algebra.smul_def]
  refine ⟨fun j => σ (b j), ?_, fun i j => ?_, fun d hd f h0 => ?_⟩
  · have := congrArg σ hu
    rw [map_sum, map_one] at this
    simpa [map_smul, Algebra.smul_def] using this
  · rw [← map_mul, hb, map_sum]
    simp [Algebra.smul_def]
  · have hq : aeval (σ x) (lowPoly d f) = 0 := by
      rw [aeval_lowPoly, hz]
      simpa using h0
    have hdvd := minpoly.dvd ℚ (σ x) hq
    have := Polynomial.natDegree_le_of_dvd hdvd (lowPoly_monic d f).ne_zero
    rw [hσmin, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, lowPoly_natDegree] at this
    omega


/-- **Soundness for one candidate.** Let `B(s)` have integer entries `Bz` of absolute sum at most
`M ≥ 1`, and let `ε` be a character. If no monic integer polynomial of degree `d`, `1 ≤ d < n`,
with coefficients of absolute value at most `(2M)ⁿ` vanishes at `z = ∑ⱼ sⱼ εⱼ`, then the
characteristic polynomial of `B(s)` is irreducible over `ℚ`. -/
theorem irreducible_of_character {s : Fin n → ℚ} (Bz : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ i l, ((Bz i l : ℤ) : ℚ) = combMat tab s i l) (M : ℕ) (hM1 : 1 ≤ M)
    (hMsum : ∑ i, ∑ l, |Bz i l| ≤ (M : ℤ)) (ε : Fin n → ℂ)
    (hunit : ∑ l, (u l : ℂ) * ε l = 1) (hprod : ∀ i j, ε i * ε j = ∑ l, (tab i j l : ℂ) * ε l)
    (hnz : ∀ d, 1 ≤ d → d < n → ∀ f : ℕ → ℤ, (∀ i < d, |f i| ≤ ((2 * M) ^ n : ℕ)) →
      (∑ j, (s j : ℂ) * ε j) ^ d + ∑ i ∈ Finset.range d, (f i : ℂ) * (∑ j, (s j : ℂ) * ε j) ^ i ≠ 0) :
    Irreducible (combMat tab s).charpoly := by
  set z : ℂ := ∑ j, (s j : ℂ) * ε j with hzdef
  set BC : Matrix (Fin n) (Fin n) ℂ := Bz.map (Int.castRingHom ℂ) with hBCdef
  have hBC : ∀ i l, BC i l = ∑ j, (s j : ℂ) * (tab i j l : ℂ) := by
    intro i l
    have := congrArg (fun q : ℚ => (q : ℂ)) (hB i l)
    simp only [Rat.cast_intCast, combMat_apply, Rat.cast_sum, Rat.cast_mul] at this
    simp only [hBCdef, Matrix.map_apply, eq_intCast]
    exact this
  -- `ε` is an eigenvector of `B(s)` with the eigenvalue `z`
  have heig : BC *ᵥ ε = z • ε := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hBC, Pi.smul_apply, smul_eq_mul, hzdef]
    calc ∑ l, (∑ j, (s j : ℂ) * (tab i j l : ℂ)) * ε l
        = ∑ j, (s j : ℂ) * ∑ l, (tab i j l : ℂ) * ε l := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (∑ j, (s j : ℂ) * ε j) * ε i := by
          simp only [← hprod, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hε : ε ≠ 0 := by
    rintro rfl
    simp at hunit
  have hev : Module.End.HasEigenvalue (Matrix.toLin' BC) z :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, heig]), hε⟩
  -- every root of the characteristic polynomial has modulus at most `M`
  have hbound : ∀ w : ℂ, BC.charpoly.IsRoot w → ‖w‖ ≤ M := by
    intro w hw
    have hw' : Module.End.HasEigenvalue (Matrix.toLin' BC) w := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact hw
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball hw'
    rw [Metric.mem_closedBall, dist_eq_norm] at hk
    have h1 : ‖w‖ ≤ ‖BC k k‖ + ∑ j ∈ Finset.univ.erase k, ‖BC k j‖ := by
      have := norm_sub_norm_le w (BC k k)
      linarith
    rw [Finset.add_sum_erase _ (fun j => ‖BC k j‖) (Finset.mem_univ k)] at h1
    have h2 : ∑ j, ‖BC k j‖ ≤ ∑ i, ∑ j, ‖BC i j‖ :=
      Finset.single_le_sum (f := fun i => ∑ j, ‖BC i j‖)
        (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ k)
    have h3 : ∑ i, ∑ j, ‖BC i j‖ = ((∑ i, ∑ l, |Bz i l| : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [hBCdef, Complex.norm_intCast]
    have h4 : ((∑ i, ∑ l, |Bz i l| : ℤ) : ℝ) ≤ M := by exact_mod_cast hMsum
    linarith
  -- the integer characteristic polynomial
  set χ : ℤ[X] := Bz.charpoly with hχ
  have hχmap : BC.charpoly = χ.map (Int.castRingHom ℂ) := Matrix.charpoly_map Bz _
  have hχmon : χ.Monic := Matrix.charpoly_monic Bz
  have hχdeg : χ.natDegree = n := by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hzroot : aeval z χ = 0 := by
    have : BC.charpoly.IsRoot z := by
      rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact hev
    rw [hχmap, IsRoot, eval_map] at this
    rw [aeval_def]
    exact this
  have hz : IsIntegral ℤ z := ⟨χ, hχmon, hzroot⟩
  set p := minpoly ℤ z with hpdef
  have hpmon : p.Monic := minpoly.monic hz
  have hdvd : p ∣ χ := minpoly.isIntegrallyClosed_dvd hz hzroot
  have hpdeg : p.natDegree ≤ n := hχdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hχmon.ne_zero
  -- the coefficients of `p` are at most `(2M)ⁿ`
  have hroots : ∀ w ∈ (p.map (algebraMap ℤ ℂ)).roots, ‖w‖ ≤ M := by
    intro w hw
    apply hbound
    have hw0 : (p.map (algebraMap ℤ ℂ)).IsRoot w := (mem_roots'.1 hw).2
    obtain ⟨q, hq⟩ := hdvd
    rw [hχmap, hq, Polynomial.map_mul, IsRoot, eval_mul]
    rw [IsRoot] at hw0
    have : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := rfl
    rw [this] at hw0
    rw [hw0, zero_mul]
  have hcoeff : ∀ i, |p.coeff i| ≤ ((2 * M) ^ n : ℕ) := by
    intro i
    have h := Polynomial.coeff_bdd_of_roots_le (algebraMap ℤ ℂ) hpmon (IsAlgClosed.splits _)
      hpdeg hroots i
    rw [coeff_map, max_eq_left (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)] at h
    have hch : (n.choose (n / 2) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n _
    have hnorm : ‖(algebraMap ℤ ℂ) (p.coeff i)‖ = (|p.coeff i| : ℝ) := by
      simp [Complex.norm_intCast]
    rw [hnorm] at h
    have : (|p.coeff i| : ℝ) ≤ (((2 * M) ^ n : ℕ) : ℝ) := by
      push_cast
      calc (|p.coeff i| : ℝ) ≤ (M : ℝ) ^ n * n.choose (n / 2) := h
        _ ≤ (M : ℝ) ^ n * 2 ^ n := by gcongr
        _ = (2 * M) ^ n := by ring
    exact_mod_cast this
  -- `p` has degree `n`
  have hpn : p.natDegree = n := by
    by_contra hne
    have hlt : p.natDegree < n := lt_of_le_of_ne hpdeg hne
    have hpos := minpoly.natDegree_pos hz
    apply hnz p.natDegree hpos hlt p.coeff (fun i _ => hcoeff i)
    have h0 : aeval z p = 0 := minpoly.aeval ℤ z
    rw [hpmon.as_sum] at h0
    simpa [map_sum] using h0
  have hpχ : χ = p := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hpmon hχmon hdvd (by omega)
  -- over `ℚ`
  have hzQ : IsIntegral ℚ z := hz.tower_top
  have hmin : minpoly ℚ z = (combMat tab s).charpoly := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, ← hpdef, ← hpχ, hχ]
    have hmap : combMat tab s = Bz.map (Int.castRingHom ℚ) := by
      ext i l; simp [← hB]
    rw [hmap, Matrix.charpoly_map]
    rfl
  rw [← hmin]
  exact minpoly.irreducible hzQ

/-- **Some candidate has an irreducible characteristic polynomial.** At the table of a field of
degree `n` and for `r ≠ 0`, the characteristic polynomial of `B(r t^·)`, the matrix of the
multiplication by `r a_t`, is irreducible for some `t ≤ (n - 1) C(n, 2)`. -/
theorem exists_irreducible_of_isFieldTable (h : IsFieldTable tab u) {r : ℚ} (hr : r ≠ 0) :
    ∃ t : ℕ, t ≤ (n - 1) * n.choose 2 ∧
      Irreducible (combMat tab fun j => r * (t : ℚ) ^ (j : ℕ)).charpoly := by
  classical
  have hid := identities_of_isFieldTable h
  obtain ⟨K, _, _, b, hb, hu⟩ := h
  have : FiniteDimensional ℚ K := Module.Finite.of_basis b
  set E := K →ₐ[ℚ] ℂ
  have hcard : Fintype.card E = n := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b, Fintype.card_fin]
  set T := (n - 1) * n.choose 2 with hTdef
  -- the element `a_t` and the polynomials of the pairs of embeddings
  let a : ℕ → K := fun t => ∑ j : Fin n, ((t : ℚ) ^ (j : ℕ)) • b j
  let P : E → E → ℂ[X] := fun σ τ => ∑ j : Fin n, C (σ (b j) - τ (b j)) * X ^ (j : ℕ)
  have hPeval : ∀ σ τ (t : ℕ), (P σ τ).eval (t : ℂ) = σ (a t) - τ (a t) := by
    intro σ τ t
    simp only [P, a, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def, map_pow, map_natCast]
    ring
  have hPne : ∀ σ τ : E, σ ≠ τ → P σ τ ≠ 0 := by
    intro σ τ hne hP
    apply hne
    have hcoef : ∀ j : Fin n, σ (b j) = τ (b j) := by
      intro j
      have := congrArg (fun q : ℂ[X] => q.coeff j) hP
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right (fun h => hij (Fin.ext h).symm)]) (by simp), ite_eq_left rfl] at this
      exact sub_eq_zero.1 this
    have hlin : σ.toLinearMap = τ.toLinearMap := b.ext fun j => hcoef j
    exact AlgHom.ext fun x => congrArg (fun f : K →ₗ[ℚ] ℂ => f x) hlin
  have hPdeg : ∀ σ τ : E, (P σ τ).natDegree ≤ n - 1 := by
    intro σ τ
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  -- the bad candidates of one pair
  let bad : Sym2 E → Finset ℕ := fun z => (Finset.range (T + 1)).filter fun t =>
    ∃ σ τ : E, z = Sym2.mk σ τ ∧ σ ≠ τ ∧ σ (a t) = τ (a t)
  let pairs : Finset (Sym2 E) := (Finset.univ : Finset E).offDiag.image Sym2.mk.uncurry
  have hbad : ∀ z ∈ pairs, (bad z).card ≤ n - 1 := by
    intro z hz
    obtain ⟨⟨σ0, τ0⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    have hne0 : σ0 ≠ τ0 := (Finset.mem_offDiag.1 hp).2.2
    have hsub : bad (Sym2.mk.uncurry (σ0, τ0)) ⊆
        (Finset.range (T + 1)).filter fun t : ℕ => (P σ0 τ0).eval (t : ℂ) = 0 := by
      intro t ht
      obtain ⟨ht, σ, τ, hz', -, he⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨ht, ?_⟩
      rw [hPeval, sub_eq_zero]
      change Sym2.mk σ0 τ0 = Sym2.mk σ τ at hz'
      rcases Sym2.eq_iff.1 hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact he
      · rw [h1, h2]; exact he.symm
    refine (Finset.card_le_card hsub).trans ?_
    have hP0 := hPne σ0 τ0 hne0
    calc ((Finset.range (T + 1)).filter fun t : ℕ => (P σ0 τ0).eval (t : ℂ) = 0).card
        ≤ (P σ0 τ0).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℂ)) ?_ ?_
          · intro t ht
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
            simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot]
            exact ht.2
          · intro x _ y _ hxy
            exact Nat.cast_injective hxy
      _ ≤ Multiset.card (P σ0 τ0).roots := Multiset.toFinset_card_le _
      _ ≤ (P σ0 τ0).natDegree := card_roots' _
      _ ≤ n - 1 := hPdeg σ0 τ0
  have hcover : ((Finset.range (T + 1)).filter fun t =>
      ∃ σ τ : E, σ ≠ τ ∧ σ (a t) = τ (a t)) ⊆ pairs.biUnion bad := by
    intro t ht
    obtain ⟨ht, σ, τ, hne, he⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_biUnion.2 ⟨Sym2.mk σ τ, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨(σ, τ), Finset.mem_offDiag.2 ⟨by simp, by simp, hne⟩, rfl⟩
    · exact Finset.mem_filter.2 ⟨ht, σ, τ, rfl, hne, he⟩
  have hcount : ((Finset.range (T + 1)).filter fun t =>
      ∃ σ τ : E, σ ≠ τ ∧ σ (a t) = τ (a t)).card ≤ T := by
    refine (Finset.card_le_card hcover).trans ?_
    refine (Finset.card_biUnion_le_card_mul pairs bad (n - 1) hbad).trans ?_
    rw [Sym2.card_image_offDiag, Finset.card_univ, hcard, hTdef, mul_comm]
  -- a good candidate
  obtain ⟨t, htT, hgood⟩ : ∃ t ∈ Finset.range (T + 1),
      ¬ ∃ σ τ : E, σ ≠ τ ∧ σ (a t) = τ (a t) := by
    by_contra hall
    push Not at hall
    have : Finset.range (T + 1) ⊆ (Finset.range (T + 1)).filter fun t =>
        ∃ σ τ : E, σ ≠ τ ∧ σ (a t) = τ (a t) := fun t ht => Finset.mem_filter.2 ⟨ht, hall t ht⟩
    have := (Finset.card_le_card this).trans hcount
    simp at this
  refine ⟨t, Nat.lt_succ_iff.1 (Finset.mem_range.1 htT), ?_⟩
  set x := ∑ j : Fin n, (r * (t : ℚ) ^ (j : ℕ)) • b j with hx
  have hσx : ∀ σ : E, σ x = (r : ℂ) * σ (a t) := by
    intro σ
    simp only [hx, a, map_sum, Algebra.smul_def, map_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_ratCast, map_pow, map_natCast, map_ratCast]
    ring
  have hinj : Function.Injective fun σ : E => σ x := by
    intro σ τ h
    by_contra hne
    apply hgood
    refine ⟨σ, τ, hne, ?_⟩
    have h' : (r : ℂ) * σ (a t) = (r : ℂ) * τ (a t) := by rw [← hσx, ← hσx]; exact h
    exact mul_left_cancel₀ (by exact_mod_cast hr) h'
  have hxint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hdegmin : n ≤ (minpoly ℚ x).natDegree := by
    have hm0 : (minpoly ℚ x).map (algebraMap ℚ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hxint)
    calc n = (Finset.univ.image fun σ : E => σ x).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
      _ ≤ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots.toFinset.card := by
          refine Finset.card_le_card fun w hw => ?_
          obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hw
          rw [Multiset.mem_toFinset, mem_roots hm0, IsRoot, eval_map, ← aeval_def,
            Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      _ ≤ Multiset.card ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots := Multiset.toFinset_card_le _
      _ ≤ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).natDegree := card_roots' _
      _ = (minpoly ℚ x).natDegree := natDegree_map _
  have hroot : aeval x (combMat tab fun j => r * (t : ℚ) ^ (j : ℕ)).charpoly = 0 :=
    aeval_charpoly_combMat hb hid _
  have hdvd := minpoly.dvd ℚ x hroot
  have heq : (combMat tab fun j => r * (t : ℚ) ^ (j : ℕ)).charpoly = minpoly ℚ x :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint)
      (Matrix.charpoly_monic _) hdvd
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hdegmin)
  rw [heq]
  exact minpoly.irreducible hxint

end Candidate

/-! ### Codes -/

section Codes

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.MatrixCode (toRat productCode lookup)

/-- The rational number `cᵢⱼˡ` of the multiplication table of a list. -/
def tabQ (c : Code) (i j l : Fin c.1.length) : ℚ := toRat (productCode c i j l)

/-- The rational coordinate `uₗ` of `1` of a list. -/
def uQ (c : Code) (l : Fin c.1.length) : ℚ := toRat (c.1.getD l (0, 1))

/-- **A code**: a list with the format of a code whose coordinates of `1` and multiplication
table are those of a basis of a number field. -/
def IsCode (c : Code) : Prop := IsCodeFormat c ∧ IsFieldTable (tabQ c) (uQ c)

/-- The product of the denominators of the multiplication table. -/
def denR (c : Code) : ℕ := ((c.2.1.flatten.flatten).map Prod.snd).prod

/-- The cleared table `r cᵢⱼˡ`, an integer. -/
def tabZ (c : Code) (i j l : ℕ) : ℤ :=
  (productCode c i j l).1 * ((denR c / (productCode c i j l).2 : ℕ) : ℤ)

/-- The cleared coordinates of `1`. -/
def unitZ (c : Code) (l : ℕ) : ℤ := (clearDen c.1).2.getD l 0

/-- **The identities in cleared integer form**. -/
def IdZ (c : Code) : Prop :=
  (∀ i < c.1.length, ∀ j < c.1.length, ∀ l < c.1.length, tabZ c i j l = tabZ c j i l) ∧
  (∀ i < c.1.length, ∀ j < c.1.length, ∀ k < c.1.length, ∀ s < c.1.length,
    ∑ l ∈ Finset.range c.1.length, tabZ c i j l * tabZ c l k s =
      ∑ l ∈ Finset.range c.1.length, tabZ c j k l * tabZ c i l s) ∧
  (∀ j < c.1.length, ∀ l < c.1.length,
    ∑ i ∈ Finset.range c.1.length, unitZ c i * tabZ c i j l =
      if j = l then ((clearDen c.1).1 : ℤ) * denR c else 0)

instance (c : Code) : Decidable (IdZ c) := by unfold IdZ; infer_instance

theorem productCode_mem {c : Code} (hc : IsCodeFormat c) {i j l : ℕ} (hi : i < c.1.length)
    (hj : j < c.1.length) (hl : l < c.1.length) :
    productCode c i j l ∈ c.2.1.flatten.flatten := by
  obtain ⟨-, -, ⟨hlen, hrow⟩, -⟩ := hc
  have hi' : i < c.2.1.length := hlen ▸ hi
  have hr := hrow (c.2.1[i]) (List.getElem_mem hi')
  have hj' : j < c.2.1[i].length := hr.1 ▸ hj
  have hv := hr.2 (c.2.1[i][j]) (List.getElem_mem hj')
  have hl' : l < c.2.1[i][j].length := hv.1 ▸ hl
  have heq : productCode c i j l = c.2.1[i][j][l] := by
    simp [productCode, lookup, List.getD_eq_getElem?_getD, hi', hj', hl']
  rw [heq]
  exact List.mem_flatten.2 ⟨_, List.mem_flatten.2 ⟨_, List.getElem_mem hi', List.getElem_mem hj'⟩,
    List.getElem_mem hl'⟩

theorem den_pos_of_mem {c : Code} (hc : IsCodeFormat c) {a : ℤ × ℕ}
    (ha : a ∈ c.2.1.flatten.flatten) : 0 < a.2 := by
  obtain ⟨-, -, ⟨-, hrow⟩, -⟩ := hc
  obtain ⟨v, hv, hav⟩ := List.mem_flatten.1 ha
  obtain ⟨row, hrw, hvr⟩ := List.mem_flatten.1 hv
  exact ((hrow row hrw).2 v hvr).2 a hav

theorem denR_pos {c : Code} (hc : IsCodeFormat c) : 0 < denR c :=
  List.prod_pos fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact den_pos_of_mem hc ha

theorem tabZ_cast {c : Code} (hc : IsCodeFormat c) {i j l : ℕ} (hi : i < c.1.length)
    (hj : j < c.1.length) (hl : l < c.1.length) :
    (tabZ c i j l : ℚ) = (denR c : ℚ) * toRat (productCode c i j l) := by
  have hm := productCode_mem hc hi hj hl
  set p := productCode c i j l
  have hpos : 0 < p.2 := den_pos_of_mem hc hm
  have hd : p.2 ∣ denR c := List.dvd_prod (List.mem_map.2 ⟨p, hm, rfl⟩)
  have hp0 : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [SymPlGH.Decision.MatrixCode.toRat_eq_div _ hpos.ne']
  change ((p.1 * ((denR c / p.2 : ℕ) : ℤ) : ℤ) : ℚ) = _
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd hp0]
  field_simp

theorem unitZ_cast {c : Code} (hc : IsCodeFormat c) {l : ℕ} (hl : l < c.1.length) :
    (unitZ c l : ℚ) = ((clearDen c.1).1 : ℚ) * toRat (c.1.getD l (0, 1)) := by
  have h := clearDen_getD hc.2.1.2 hl
  have hv : c.1.getD l (0, 1) = c.1[l] := by simp [List.getD_eq_getElem?_getD, hl]
  rw [unitZ, h, hv]

theorem clearDen_unit_pos {c : Code} (hc : IsCodeFormat c) : 0 < (clearDen c.1).1 :=
  clearDen_pos hc.2.1.2

/-- **The cleared identities are the identities.** -/
theorem idZ_iff {c : Code} (hc : IsCodeFormat c) : IdZ c ↔ TableIdentities (tabQ c) (uQ c) := by
  have hr : (0 : ℚ) < denR c := by exact_mod_cast denR_pos hc
  have hu : (0 : ℚ) < (clearDen c.1).1 := by exact_mod_cast clearDen_unit_pos hc
  have hT : ∀ (i j l : Fin c.1.length), (tabZ c i j l : ℚ) = (denR c : ℚ) * tabQ c i j l :=
    fun i j l => tabZ_cast hc i.2 j.2 l.2
  have hU : ∀ l : Fin c.1.length, (unitZ c l : ℚ) = ((clearDen c.1).1 : ℚ) * uQ c l :=
    fun l => unitZ_cast hc l.2
  have hcomm : ∀ i j l : Fin c.1.length, tabZ c i j l = tabZ c j i l ↔ tabQ c i j l = tabQ c j i l := by
    intro i j l
    rw [← Int.cast_inj (α := ℚ), hT, hT]
    exact mul_right_inj' hr.ne'
  have hassoc : ∀ i j k s : Fin c.1.length,
      (∑ l ∈ Finset.range c.1.length, tabZ c i j l * tabZ c l k s =
        ∑ l ∈ Finset.range c.1.length, tabZ c j k l * tabZ c i l s) ↔
      ∑ l, tabQ c i j l * tabQ c l k s = ∑ l, tabQ c j k l * tabQ c i l s := by
    intro i j k s
    rw [← Int.cast_inj (α := ℚ), Finset.sum_range, Finset.sum_range]
    push_cast
    simp only [hT]
    constructor
    · intro h
      have : (denR c : ℚ) ^ 2 * ∑ l, tabQ c i j l * tabQ c l k s =
          (denR c : ℚ) ^ 2 * ∑ l, tabQ c j k l * tabQ c i l s := by
        rw [Finset.mul_sum, Finset.mul_sum]
        convert h using 2 <;> ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') this
    · intro h
      have := congrArg (fun x => (denR c : ℚ) ^ 2 * x) h
      simp only [Finset.mul_sum] at this
      convert this using 2 <;> ring
  have hunit : ∀ j l : Fin c.1.length,
      (∑ i ∈ Finset.range c.1.length, unitZ c i * tabZ c i j l =
        if (j : ℕ) = l then ((clearDen c.1).1 : ℤ) * denR c else 0) ↔
      ∑ i, uQ c i * tabQ c i j l = if j = l then 1 else 0 := by
    intro j l
    rw [← Int.cast_inj (α := ℚ), Finset.sum_range]
    push_cast
    simp only [hT, hU, Fin.val_eq_val]
    have hk : ((clearDen c.1).1 : ℚ) * denR c ≠ 0 := mul_ne_zero hu.ne' hr.ne'
    have e : ∀ x : ℚ, (∑ i : Fin c.1.length, ((clearDen c.1).1 : ℚ) * uQ c i *
        ((denR c : ℚ) * tabQ c i j l)) = ((clearDen c.1).1 : ℚ) * denR c * ∑ i, uQ c i * tabQ c i j l
        := fun _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e 0]
    split_ifs
    · constructor
      · intro h; exact mul_left_cancel₀ hk (h.trans (mul_one _).symm)
      · intro h; rw [h, mul_one]
    · constructor
      · intro h; exact (mul_eq_zero.1 h).resolve_left hk
      · intro h; rw [h, mul_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i j l => (hcomm i j l).1 (h1 i i.2 j j.2 l l.2),
      fun i j k s => (hassoc i j k s).1 (h2 i i.2 j j.2 k k.2 s s.2),
      fun j l => (hunit j l).1 (h3 j j.2 l l.2)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i hi j hj l hl => (hcomm ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩).2 (h1 _ _ _),
      fun i hi j hj k hk s hs => (hassoc ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨s, hs⟩).2 (h2 _ _ _ _),
      fun j hj l hl => (hunit ⟨j, hj⟩ ⟨l, hl⟩).2 (h3 _ _)⟩

end Codes

/-! ### The test of one candidate -/

section Candidates

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.MatrixCode (toRat productCode lookup)

/-- The vector `sⱼ = r tʲ`: `B(s)` is the matrix of the multiplication by `r a_t`. -/
def candS (c : Code) (t : ℕ) (j : Fin c.1.length) : ℚ := (denR c : ℚ) * (t : ℚ) ^ (j : ℕ)

/-- **The polynomial of the candidate `t`**: the characteristic polynomial of the multiplication
by `r a_t`, `a_t = ∑ⱼ tʲ eⱼ`, in the basis `e`. -/
def charPoly (c : Code) (t : ℕ) : ℚ[X] := (combMat (tabQ c) (candS c t)).charpoly

theorem charPoly_natDegree (c : Code) (t : ℕ) : (charPoly c t).natDegree = c.1.length := by
  rw [charPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The integer entries of `B(r t^·)`. -/
def bZ (c : Code) (t i l : ℕ) : ℤ := ∑ j ∈ Finset.range c.1.length, (t : ℤ) ^ j * tabZ c i j l

/-- `M = max(1, ∑ |B(i, l)|)`. -/
def mBd (c : Code) (t : ℕ) : ℕ :=
  max 1 (∑ i ∈ Finset.range c.1.length, ∑ l ∈ Finset.range c.1.length, (bZ c t i l).natAbs)

/-- `H = (2M)ⁿ`. -/
def hBd (c : Code) (t : ℕ) : ℕ := (2 * mBd c t) ^ c.1.length

/-- `z = ∑ⱼ r tʲ εⱼ` as a complex polynomial in the unknowns. -/
def zCP (c : Code) (t : ℕ) : CP :=
  CP.lin ((List.range c.1.length).map fun j => (denR c : ℤ) * (t : ℤ) ^ j)

/-- The integers `-H, …, H`. -/
def coeffList (H : ℕ) : List ℤ := (List.range (2 * H + 1)).map fun i : ℕ => (i : ℤ) - (H : ℤ)

/-- The monic polynomials of degree `d` with coefficients in `-H, …, H`, evaluated at `z` by
Horner's rule from `1`. -/
def roundCP (z : CP) (H : ℕ) : ℕ → List CP
  | 0 => [CP.int 1]
  | d + 1 => (roundCP z H d).flatMap fun q => (coeffList H).map fun b => CP.add (CP.mul z q) (CP.int b)

/-- The polynomials of degree `1, …, n - 1` of the candidate `t`. -/
def lowCP (c : Code) (t : ℕ) : List CP :=
  (List.range (c.1.length - 1)).flatMap fun d => roundCP (zCP c t) (hBd c t) (d + 1)

/-- **The atoms of the candidate `t`**: the nonvanishing of the polynomials `lowCP`. -/
def candidateAtoms (c : Code) (t : ℕ) : List Atom := (lowCP c t).map Sheet.nzAtom

/-- **The exact test of the candidate `t`**: the real solver decides whether the embedding
equations and the atoms of the candidate have a common solution. -/
def candidateTest (c : Code) (t : ℕ) : Bool :=
  decideTokens (exTokens (2 * c.1.length) (conjCode (embedAtoms c ++ candidateAtoms c t)))

/-- **The function of Lemma 45.4.** -/
def codeTest (c : Code) : Bool :=
  decide (IsCodeFormat c) && decide (IdZ c) &&
    (List.range ((c.1.length - 1) * c.1.length.choose 2 + 1)).any (candidateTest c)

theorem mem_coeffList {H : ℕ} {b : ℤ} : b ∈ coeffList H ↔ |b| ≤ H := by
  simp only [coeffList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : (i : ℤ) < 2 * H + 1 := by exact_mod_cast hi
    rw [abs_le]; constructor <;> omega
  · intro h
    rw [abs_le] at h
    refine ⟨(b + H).toNat, ?_, ?_⟩
    · have : ((b + H).toNat : ℤ) < 2 * H + 1 := by omega
      exact_mod_cast this
    · omega

theorem roundCP_eval (z : CP) (H : ℕ) (y : ℕ → ℝ) :
    ∀ d, ∀ q ∈ roundCP z H d, ∃ f : ℕ → ℤ,
      q.eval y = z.eval y ^ d + ∑ i ∈ Finset.range d, (f i : ℂ) * z.eval y ^ i
  | 0, q, hq => by
    simp only [roundCP, List.mem_singleton] at hq
    exact ⟨0, by simp [hq]⟩
  | d + 1, q, hq => by
    simp only [roundCP, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨q', hq', b, -, rfl⟩ := hq
    obtain ⟨f, hf⟩ := roundCP_eval z H y d q' hq'
    refine ⟨fun i => if i = 0 then b else f (i - 1), ?_⟩
    rw [CP.eval_add, CP.eval_mul, CP.eval_int, hf, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [ite_eq_left, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_zero, mul_one]
    rw [pow_succ]
    simp only [pow_succ]
    ring_nf

theorem roundCP_complete (z : CP) (H : ℕ) (y : ℕ → ℝ) :
    ∀ d, ∀ f : ℕ → ℤ, (∀ i < d, |f i| ≤ H) → ∃ q ∈ roundCP z H d,
      q.eval y = z.eval y ^ d + ∑ i ∈ Finset.range d, (f i : ℂ) * z.eval y ^ i
  | 0, f, _ => ⟨CP.int 1, by simp [roundCP], by simp⟩
  | d + 1, f, hf => by
    obtain ⟨q', hq', he⟩ := roundCP_complete z H y d (fun i => f (i + 1))
      (fun i hi => hf (i + 1) (by omega))
    refine ⟨CP.add (CP.mul z q') (CP.int (f 0)), ?_, ?_⟩
    · simp only [roundCP, List.mem_flatMap, List.mem_map]
      exact ⟨q', hq', f 0, mem_coeffList.2 (hf 0 (by omega)), rfl⟩
    · rw [CP.eval_add, CP.eval_mul, CP.eval_int, he, Finset.sum_range_succ', mul_add,
        Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      ring_nf

theorem zCP_eval (c : Code) (t : ℕ) (y : ℕ → ℝ) :
    (zCP c t).eval y = ∑ j : Fin c.1.length, ((candS c t j : ℚ) : ℂ) * CP.unknown y j := by
  rw [zCP, CP.eval_lin, List.length_map, List.length_range, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [List.getD_eq_getElem?_getD, j.2, candS]

theorem embedAtoms_iff {c : Code} (hc : IsCodeFormat c) (y : ℕ → ℝ) :
    (∀ a ∈ embedAtoms c, Atom.Holds y a) ↔
      (∑ l : Fin c.1.length, (uQ c l : ℂ) * CP.unknown y l = 1) ∧
      ∀ i j : Fin c.1.length, CP.unknown y i * CP.unknown y j =
        ∑ l : Fin c.1.length, (tabQ c i j l : ℂ) * CP.unknown y l := by
  obtain ⟨-, ⟨hlen1, hpos1⟩, hT, -⟩ := hc
  rw [embedAtoms_holds_iff]
  have hL0 : ((clearDen c.1).1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (clearDen_pos hpos1).ne'
  have hunit : (CP.sub (CP.lin (clearDen c.1).2) (CP.int (clearDen c.1).1)).eval y = 0 ↔
      ∑ l : Fin c.1.length, (uQ c l : ℂ) * CP.unknown y l = 1 := by
    rw [CP.eval_sub, eval_lin_clearDen y _ hpos1, CP.eval_int, sub_eq_zero, Finset.sum_range]
    simp only [uQ]
    constructor
    · intro h
      exact mul_left_cancel₀ hL0 (h.trans (by push_cast; ring))
    · intro h; rw [h]; push_cast; ring
  have hprod : ∀ i j : Fin c.1.length,
      (CP.sub (CP.mul (CP.int (clearDen ((c.2.1.getD i []).getD j [])).1)
        (CP.mul (CP.var i) (CP.var j))) (CP.lin (clearDen ((c.2.1.getD i []).getD j [])).2)).eval y
        = 0 ↔ CP.unknown y i * CP.unknown y j =
          ∑ l : Fin c.1.length, (tabQ c i j l : ℂ) * CP.unknown y l := by
    intro i j
    have hv := getD_mem_of_tableFormat hT i.2 j.2
    have hL : ((clearDen ((c.2.1.getD i []).getD j [])).1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (clearDen_pos hv.2).ne'
    rw [CP.eval_sub, eval_lin_clearDen y _ hv.2, CP.eval_mul, CP.eval_int, CP.eval_mul,
      CP.eval_var, CP.eval_var, sub_eq_zero, hv.1, Finset.sum_range]
    have hsum : ∑ k : Fin c.1.length,
        (toRat (((c.2.1.getD i []).getD j []).getD k (0, 1)) : ℂ) * CP.unknown y k =
        ∑ l : Fin c.1.length, (tabQ c i j l : ℂ) * CP.unknown y l := rfl
    rw [hsum]
    constructor
    · intro h; exact mul_left_cancel₀ hL (h.trans (by ring))
    · intro h; rw [h]; push_cast; ring
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hunit.1 h1, fun i j => (hprod i j).1 (h2 i i.2 j j.2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hunit.2 h1, fun i hi j hj => (hprod ⟨i, hi⟩ ⟨j, hj⟩).2 (h2 _ _)⟩

/-- Real and imaginary parts of `n` complex numbers as `2n` reals. -/
def partsOf {n : ℕ} (ε : Fin n → ℂ) : List ℝ :=
  (List.range (2 * n)).map fun m =>
    if h : m / 2 < n then (if m % 2 = 0 then (ε ⟨m / 2, h⟩).re else (ε ⟨m / 2, h⟩).im) else 0

theorem length_partsOf {n : ℕ} (ε : Fin n → ℂ) : (partsOf ε).length = 2 * n := by
  simp [partsOf]

theorem unknown_partsOf {n : ℕ} (ε : Fin n → ℂ) (k : Fin n) :
    CP.unknown (envOf (partsOf ε)) k = ε k := by
  have h1 : 2 * (k : ℕ) < 2 * n := by omega
  have h2 : 2 * (k : ℕ) + 1 < 2 * n := by omega
  apply Complex.ext
  · simp [CP.unknown, envOf, partsOf, List.getD_eq_getElem?_getD, h1]
  · simp only [CP.unknown, envOf, partsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h2, Option.map_some, Option.getD_some]
    have : (2 * (k : ℕ) + 1) / 2 = k := by omega
    simp [this, Nat.add_mod]

theorem candidateTest_iff (c : Code) (t : ℕ) :
    candidateTest c t = true ↔ ∃ L : List ℝ, L.length = 2 * c.1.length ∧
      (∀ a ∈ embedAtoms c, Atom.Holds (envOf L) a) ∧
      ∀ q ∈ lowCP c t, q.eval (envOf L) ≠ 0 := by
  rw [candidateTest, ← code_conjF, decideTokens_exTokens]
  simp only [holds_conjF, List.mem_append, candidateAtoms, List.mem_map]
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨L, hL, fun a ha => h a (Or.inl ha),
      fun q hq => (Sheet.holds_nzAtom _ q).1 (h _ (Or.inr ⟨q, hq, rfl⟩))⟩
  · rintro ⟨L, hL, h1, h2⟩
    refine ⟨L, hL, ?_⟩
    rintro a (ha | ⟨q, hq, rfl⟩)
    · exact h1 a ha
    · exact (Sheet.holds_nzAtom _ q).2 (h2 q hq)

theorem bZ_cast {c : Code} (hc : IsCodeFormat c) (t : ℕ) (i l : Fin c.1.length) :
    ((bZ c t i l : ℤ) : ℚ) = combMat (tabQ c) (candS c t) i l := by
  rw [combMat_apply, bZ, Finset.sum_range]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tabZ_cast hc i.2 j.2 l.2, candS, tabQ]
  ring

/-- **Soundness of the test of one candidate.** -/
theorem irreducible_of_candidateTest {c : Code} (hc : IsCodeFormat c) {t : ℕ}
    (ht : candidateTest c t = true) : Irreducible (charPoly c t) := by
  obtain ⟨L, -, hemb, hlow⟩ := (candidateTest_iff c t).1 ht
  set y := envOf L
  obtain ⟨hunit, hprod⟩ := (embedAtoms_iff hc y).1 hemb
  have hz := zCP_eval c t y
  refine irreducible_of_character (u := uQ c) (Matrix.of fun i l => bZ c t i l)
    (fun i l => bZ_cast hc t i l) (mBd c t) (le_max_left _ _) ?_ (fun k => CP.unknown y k)
    hunit hprod ?_
  · show ∑ i : Fin c.1.length, ∑ l : Fin c.1.length, |bZ c t i l| ≤ _
    have : ∑ i : Fin c.1.length, ∑ l : Fin c.1.length, |bZ c t i l| =
        ((∑ i ∈ Finset.range c.1.length, ∑ l ∈ Finset.range c.1.length,
          (bZ c t i l).natAbs : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range]
    rw [this]
    exact_mod_cast le_max_right _ _
  · intro d hd1 hdn f hf
    obtain ⟨q, hq, he⟩ := roundCP_complete (zCP c t) (hBd c t) y d f hf
    have hmem : q ∈ lowCP c t := by
      simp only [lowCP, List.mem_flatMap, List.mem_range]
      exact ⟨d - 1, by omega, by rw [Nat.sub_add_cancel hd1]; exact hq⟩
    have := hlow q hmem
    rw [he, hz] at this
    exact this

/-- **Completeness of the test of one candidate.** -/
theorem candidateTest_of_irreducible {c : Code} (hc : IsCodeFormat c)
    (h : IsFieldTable (tabQ c) (uQ c)) {t : ℕ} (hirr : Irreducible (charPoly c t)) :
    candidateTest c t = true := by
  obtain ⟨ε, hunit, hprod, hnz⟩ := exists_character_of_irreducible h hirr
  rw [candidateTest_iff]
  refine ⟨partsOf ε, length_partsOf ε, ?_, ?_⟩
  · rw [embedAtoms_iff hc]
    simp only [unknown_partsOf]
    exact ⟨hunit, hprod⟩
  · intro q hq
    simp only [lowCP, List.mem_flatMap, List.mem_range] at hq
    obtain ⟨d, hd, hq⟩ := hq
    obtain ⟨f, hf⟩ := roundCP_eval (zCP c t) (hBd c t) (envOf (partsOf ε)) (d + 1) q hq
    rw [hf, zCP_eval]
    simp only [unknown_partsOf]
    have := hnz (d + 1) (by omega) (fun i => (f i : ℚ))
    simpa using this

end Candidates

/-! ### The function -/

section Function

open SymPlGH.Decision.Run

/-- **The value is `true` exactly at the codes.** -/
theorem codeTest_eq_true_iff (c : Code) : codeTest c = true ↔ IsCode c := by
  unfold codeTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hc, hid⟩, t, -, ht⟩
    exact ⟨hc, isFieldTable_of_irreducible _ _ ((idZ_iff hc).1 hid) (candS c t)
      (irreducible_of_candidateTest hc ht)⟩
  · rintro ⟨hc, hF⟩
    have hr : (denR c : ℚ) ≠ 0 := by exact_mod_cast (denR_pos hc).ne'
    obtain ⟨t, htT, hirr⟩ := exists_irreducible_of_isFieldTable hF hr
    exact ⟨⟨hc, (idZ_iff hc).2 (identities_of_isFieldTable hF)⟩, t, by omega,
      candidateTest_of_irreducible hc hF hirr⟩

/-- **The value is `false` at every list without the format of a code.** -/
theorem codeTest_of_not_format {c : Code} (h : ¬ IsCodeFormat c) : codeTest c = false := by
  simp [codeTest, h]

/-- **On a list with the format of a code** the value is `true` exactly when the identities hold
and one of the `(n - 1) C(n, 2) + 1` polynomials `charPoly c t`, `t ≤ (n - 1) C(n, 2)`, each of
degree `n`, is irreducible over `ℚ`. -/
theorem codeTest_eq_true_iff_of_format {c : Code} (hc : IsCodeFormat c) :
    codeTest c = true ↔ TableIdentities (tabQ c) (uQ c) ∧
      ∃ t ≤ (c.1.length - 1) * c.1.length.choose 2, Irreducible (charPoly c t) := by
  unfold codeTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, hc,
    true_and]
  constructor
  · rintro ⟨hid, t, htT, ht⟩
    exact ⟨(idZ_iff hc).1 hid, t, by omega, irreducible_of_candidateTest hc ht⟩
  · rintro ⟨hid, t, htT, hirr⟩
    have hF := isFieldTable_of_irreducible _ _ hid (candS c t) hirr
    exact ⟨(idZ_iff hc).2 hid, t, by omega, candidateTest_of_irreducible hc hF hirr⟩

end Function

/-! ### The function as a program -/

namespace Program

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog
open SymPlGH.Decision.RealTest.Prog (flatMap append nil intPow natMax mpAdd tokenT atomT any eval_natMax
  eval_intPow eval_any)
open SymPlGH.Decision.Run.Sheet.Prog (nzAtomE eval_nzAtomE)
open SymPlGH.Decision.MatrixCode (productCode lookup)

/-- The variable `4`. -/
abbrev v4 {Γ : List Ty} {a b c d τ : Ty} : Expr (a :: b :: c :: d :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there .here))))

@[simp] theorem eval_v4 {Γ : List Ty} {a b c d τ : Ty} (e : Env (a :: b :: c :: d :: τ :: Γ)) :
    (v4 : Expr (a :: b :: c :: d :: τ :: Γ) τ).eval e = e.2.2.2.2.1 := rfl

/-- Natural powers. -/
def natPowE {Γ : List Ty} (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) (· ^ ·)
    (SymPlGH.Decision.PolynomialCertificates.pow_primrec Primrec.nat_mul) a b

@[simp] theorem eval_natPowE {Γ : List Ty} (env : Env Γ) (a b : Expr Γ .nat) :
    (natPowE a b).eval env = (a.eval env : ℕ) ^ (b.eval env : ℕ) := rfl

/-- The absolute value of an integer, as a natural number. -/
def natAbsE {Γ : List Ty} (a : Expr Γ .int) : Expr Γ .nat :=
  .prim (σ := .int) (τ := .nat) Int.natAbs SymPlGH.Decision.intNatAbs_primrec a

@[simp] theorem eval_natAbsE {Γ : List Ty} (env : Env Γ) (a : Expr Γ .int) :
    (natAbsE a).eval env = (a.eval env : ℤ).natAbs := rfl

/-- The natural part of an integer. -/
def toNatE {Γ : List Ty} (a : Expr Γ .int) : Expr Γ .nat :=
  .prim (σ := .int) (τ := .nat) Int.toNat SymPlGH.Algorithm.Language.intToNat_primrec a

@[simp] theorem eval_toNatE {Γ : List Ty} (env : Env Γ) (a : Expr Γ .int) :
    (toNatE a).eval env = (a.eval env : ℤ).toNat := rfl

/-- `CP.add`. -/
def cpAdd {Γ : List Ty} (a b : Expr Γ cpT) : Expr Γ cpT :=
  .pair (mpAdd (fst a) (fst b)) (mpAdd (snd a) (snd b))

@[simp] theorem eval_cpAdd {Γ : List Ty} (env : Env Γ) (a b : Expr Γ cpT) :
    (cpAdd a b).eval env = CP.add (a.eval env) (b.eval env) := rfl

theorem foldl_add_range (f : ℕ → ℤ) (n : ℕ) :
    (List.range n).foldl (fun acc x => acc + f x) 0 = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

/-- `denR`. -/
def denRP : Expr [codeT] .nat :=
  .fold (flatMap (flatMap (fst (snd v0)) v0) v0) (.const 1) (natMul v1 (snd v0))

theorem eval_denRP (env : Env [codeT]) : denRP.eval env = denR env.1 := by
  obtain ⟨c, ⟨⟩⟩ := env
  simp only [denRP, eval_fold, eval_natMul, eval_v1, eval_snd, eval_v0, eval_const,
    Prog.eval_flatMap, eval_fst, denR, List.flatMap_id']
  rw [← List.foldl_map (g := fun acc x => acc * x), SymPlGH.Decision.Run.Prog.foldl_mul_nat,
    one_mul]

/-- `tabZ`. Input `(c, i, j, l)`. -/
def tabZP : Expr [.prod codeT (.prod .nat (.prod .nat .nat))] .int :=
  .let_ (getD (getD (getD (fst (snd (fst v0))) (fst (snd v0)) []) (fst (snd (snd v0))) [])
      (snd (snd (snd v0))) (0, 1))
    (intMul (fst v0) (intOfNat (natDiv (call denRP (fst v1)) (snd v0))))

theorem eval_tabZP (env : Env [.prod codeT (.prod .nat (.prod .nat .nat))]) :
    tabZP.eval env = tabZ env.1.1 env.1.2.1 env.1.2.2.1 env.1.2.2.2 := by
  obtain ⟨⟨c, i, j, l⟩, ⟨⟩⟩ := env
  simp only [tabZP, eval_let, eval_intMul, eval_fst, eval_v0, eval_intOfNat, eval_natDiv,
    eval_call, eval_v1, eval_snd, eval_getD, eval_denRP, tabZ, productCode, lookup]

/-- `bZ`. Input `(c, t, i, l)`. -/
def bZP : Expr [.prod codeT (.prod .nat (.prod .nat .nat))] .int :=
  sumZ (range (length (fst (fst v0))))
    (intMul (intPow (intOfNat (fst (snd v1))) v0)
      (call tabZP (.pair (fst v1) (.pair (fst (snd (snd v1))) (.pair v0 (snd (snd (snd v1))))))))

theorem eval_bZP (env : Env [.prod codeT (.prod .nat (.prod .nat .nat))]) :
    bZP.eval env = bZ env.1.1 env.1.2.1 env.1.2.2.1 env.1.2.2.2 := by
  obtain ⟨⟨c, t, i, l⟩, ⟨⟩⟩ := env
  simp only [bZP, eval_sumZ, eval_range, eval_length, eval_fst, eval_v0, eval_intMul,
    Prog.eval_intPow, eval_intOfNat, eval_snd, eval_v1, eval_call, eval_pair, eval_tabZP]
  rw [foldl_add_range (fun x => (t : ℤ) ^ x * tabZ c i x l), bZ]

/-- `mBd`. Input `(c, t)`. -/
def mBdP : Expr [.prod codeT .nat] .nat :=
  natMax (.const 1) (toNatE (sumZ (range (length (fst (fst v0))))
    (sumZ (range (length (fst (fst v1))))
      (intOfNat (natAbsE (call bZP (.pair (fst v2) (.pair (snd v2) (.pair v1 v0)))))))))

theorem eval_mBdP (env : Env [.prod codeT .nat]) : mBdP.eval env = mBd env.1.1 env.1.2 := by
  obtain ⟨⟨c, t⟩, ⟨⟩⟩ := env
  simp only [mBdP, eval_natMax, eval_const, eval_toNatE, eval_sumZ, eval_range, eval_length,
    eval_fst, eval_v0, eval_v1, eval_intOfNat, eval_natAbsE, eval_call, eval_pair, eval_snd,
    eval_v2, eval_bZP]
  rw [foldl_add_range]
  simp only [foldl_add_range]
  rw [mBd]
  congr 1
  rw [← Int.toNat_natCast (∑ i ∈ Finset.range c.1.length, ∑ l ∈ Finset.range c.1.length,
    (bZ c t i l).natAbs)]
  push_cast
  rfl

/-- `zCP`. Input `(c, t)`. -/
def zP : Expr [.prod codeT .nat] cpT :=
  call linP (map (range (length (fst (fst v0))))
    (intMul (intOfNat (call denRP (fst v1))) (intPow (intOfNat (snd v1)) v0)))

theorem eval_zP (env : Env [.prod codeT .nat]) : zP.eval env = zCP env.1.1 env.1.2 := by
  obtain ⟨⟨c, t⟩, ⟨⟩⟩ := env
  simp only [zP, eval_call, eval_map, eval_range, eval_length, eval_fst, eval_v0, eval_intMul,
    eval_intOfNat, eval_denRP, Prog.eval_intPow, eval_snd, eval_v1, eval_linP, zCP]

/-- `coeffList`. -/
def coeffsP : Expr [.nat] (.list .int) :=
  map (range (natAdd (natMul (.const 2) v0) (.const 1))) (intSub (intOfNat v0) (intOfNat v1))

theorem eval_coeffsP (env : Env [.nat]) : coeffsP.eval env = coeffList env.1 := by
  obtain ⟨H, ⟨⟩⟩ := env
  simp only [coeffsP, eval_map, eval_range, eval_natAdd, eval_natMul, eval_const, eval_v0,
    eval_intSub, eval_intOfNat, eval_v1, coeffList]

/-- One Horner step. Input `(z, coefficients, list)`. -/
def stepP : Expr [.prod cpT (.prod (.list .int) (.list cpT))] (.list cpT) :=
  flatMap (snd (snd v0)) (map (fst (snd v1)) (cpAdd (cpMul (fst v2) v1) (cpInt v0)))

theorem eval_stepP (env : Env [.prod cpT (.prod (.list .int) (.list cpT))]) :
    stepP.eval env = env.1.2.2.flatMap fun q =>
      env.1.2.1.map fun b => CP.add (CP.mul env.1.1 q) (CP.int b) := by
  obtain ⟨⟨z, cs, L⟩, ⟨⟩⟩ := env
  simp only [stepP, Prog.eval_flatMap, eval_snd, eval_v0, eval_map, eval_fst, eval_v1,
    eval_cpAdd, eval_cpMul, eval_v2, eval_cpInt]

/-- `roundCP`. Input `(z, H, d)`. -/
def roundsP : Expr [.prod cpT (.prod .nat .nat)] (.list cpT) :=
  .natRec (snd (snd v0)) (cons (cpInt (.const 1)) nil)
    (call stepP (.pair (fst v2) (.pair (call coeffsP (fst (snd v2))) v1)))

theorem eval_roundsP (env : Env [.prod cpT (.prod .nat .nat)]) :
    roundsP.eval env = roundCP env.1.1 env.1.2.1 env.1.2.2 := by
  obtain ⟨⟨z, H, d⟩, ⟨⟩⟩ := env
  simp only [roundsP, eval_natRec, eval_snd, eval_v0, eval_cons, eval_cpInt, eval_const,
    Prog.eval_nil, eval_call, eval_pair, eval_fst, eval_v2, eval_coeffsP, eval_v1, eval_stepP]
  induction d with
  | zero => rfl
  | succ d ih => simp only [roundCP, ← ih]

/-- `candidateAtoms`. Input `(c, t)`. -/
def lowAtomsP : Expr [.prod codeT .nat] (.list atomT) :=
  .let_ (call mBdP v0)
    (.let_ (natPowE (natMul (.const 2) v0) (length (fst (fst v1))))
      (map (flatMap (range (natSub (length (fst (fst v2))) (.const 1)))
          (call roundsP (.pair (call zP v3) (.pair v1 (natAdd v0 (.const 1))))))
        (nzAtomE v0)))

theorem eval_lowAtomsP (env : Env [.prod codeT .nat]) :
    lowAtomsP.eval env = candidateAtoms env.1.1 env.1.2 := by
  obtain ⟨⟨c, t⟩, ⟨⟩⟩ := env
  simp only [lowAtomsP, eval_let, eval_call, eval_v0, eval_mBdP, eval_map, Prog.eval_flatMap,
    eval_range, eval_natSub, eval_length, eval_fst, eval_v2, eval_const, eval_pair, eval_zP,
    eval_v3, eval_v1, eval_natAdd, eval_roundsP, eval_natPowE, eval_natMul, eval_nzAtomE,
    candidateAtoms, lowCP, hBd]

/-- `candidateTest`. Input `(c, t)`. -/
def candTestP : Expr [.prod codeT .nat] .bool :=
  .comp (σ := .list tokenT) (τ := .bool) decideTokens decideTokens_computable
    (.comp (σ := .prod .nat (.list tokenT)) (τ := .list tokenT) (fun p => exTokens p.1 p.2)
      exTokens_computable
      (.pair (natMul (.const 2) (length (fst (fst v0))))
        (append (call embedTokensP (fst v0))
          (flatMap (call lowAtomsP v0)
            (cons (.pair (.const 0) v0) (cons (.const ((3, noAtom) : Token)) nil))))))

theorem eval_candTestP (env : Env [.prod codeT .nat]) :
    candTestP.eval env = candidateTest env.1.1 env.1.2 := by
  obtain ⟨⟨c, t⟩, ⟨⟩⟩ := env
  simp only [candTestP, Expr.eval, Mem.get, eval_natMul, eval_length, eval_fst,
    Prog.eval_append, eval_call, eval_embedTokensP, Prog.eval_flatMap, eval_lowAtomsP,
    eval_cons, Prog.eval_nil, candidateTest, conjCode, List.flatMap_append, List.cons_append]

/-- The commutativity test. -/
def commP : Expr [codeT] .bool :=
  forallLt (length (fst v0)) (forallLt (length (fst v1)) (forallLt (length (fst v2))
    (intEq (call tabZP (.pair v3 (.pair v2 (.pair v1 v0))))
      (call tabZP (.pair v3 (.pair v1 (.pair v2 v0)))))))

/-- The associativity test at `(c, i, j, k, s)`. -/
def assocAtP : Expr [.prod codeT (.prod .nat (.prod .nat (.prod .nat .nat)))] .bool :=
  intEq
    (sumZ (range (length (fst (fst v0))))
      (intMul (call tabZP (.pair (fst v1) (.pair (fst (snd v1)) (.pair (fst (snd (snd v1))) v0))))
        (call tabZP (.pair (fst v1) (.pair v0 (.pair (fst (snd (snd (snd v1))))
          (snd (snd (snd (snd v1))))))))))
    (sumZ (range (length (fst (fst v0))))
      (intMul (call tabZP (.pair (fst v1) (.pair (fst (snd (snd v1)))
          (.pair (fst (snd (snd (snd v1)))) v0))))
        (call tabZP (.pair (fst v1) (.pair (fst (snd v1)) (.pair v0
          (snd (snd (snd (snd v1))))))))))

/-- The associativity test. -/
def assoc_p : Expr [codeT] .bool :=
  forallLt (length (fst v0)) (forallLt (length (fst v1)) (forallLt (length (fst v2))
    (forallLt (length (fst v3)) (call assocAtP (.pair v4 (.pair v3 (.pair v2 (.pair v1 v0))))))))

/-- The unit test. -/
def unitP : Expr [codeT] .bool :=
  forallLt (length (fst v0)) (forallLt (length (fst v1))
    (intEq (sumZ (range (length (fst v2)))
        (intMul (getD (snd (call clearDenP (fst v3))) v0 0)
          (call tabZP (.pair v3 (.pair v0 (.pair v2 v1))))))
      (.cond (natEq v1 v0)
        (intMul (intOfNat (fst (call clearDenP (fst v2)))) (intOfNat (call denRP v2)))
        (.const 0))))

/-- **The function as a program.** -/
def codeTestP : Expr [codeT] .bool :=
  and (and (.prim (σ := codeT) (τ := .bool) (fun c => decide (IsCodeFormat c))
      isCodeFormat_primrec.decide v0)
    (and (call commP v0) (and (call assoc_p v0) (call unitP v0))))
    (any (range (natAdd (natMul (natSub (length (fst v0)) (.const 1))
        (natDiv (natMul (length (fst v0)) (natSub (length (fst v0)) (.const 1))) (.const 2)))
        (.const 1)))
      (call candTestP (.pair v1 v0)))

theorem eval_commP (env : Env [codeT]) : commP.eval env = true ↔
    ∀ i < env.1.1.length, ∀ j < env.1.1.length, ∀ l < env.1.1.length,
      tabZ env.1 i j l = tabZ env.1 j i l := by
  obtain ⟨c, ⟨⟩⟩ := env
  simp [commP, eval_tabZP]

theorem eval_assocP (env : Env [codeT]) : assoc_p.eval env = true ↔
    ∀ i < env.1.1.length, ∀ j < env.1.1.length, ∀ k < env.1.1.length, ∀ s < env.1.1.length,
      ∑ l ∈ Finset.range env.1.1.length, tabZ env.1 i j l * tabZ env.1 l k s =
        ∑ l ∈ Finset.range env.1.1.length, tabZ env.1 j k l * tabZ env.1 i l s := by
  obtain ⟨c, ⟨⟩⟩ := env
  simp only [assoc_p, assocAtP, eval_forallLt, eval_call, eval_pair, eval_v0, eval_v1, eval_v2,
    eval_v3, eval_v4, eval_length, eval_fst, eval_intEq, eval_sumZ, eval_range, eval_intMul,
    eval_snd, eval_tabZP, List.all_eq_true, List.mem_range, decide_eq_true_eq, foldl_add_range]

theorem eval_unitP (env : Env [codeT]) : unitP.eval env = true ↔
    ∀ j < env.1.1.length, ∀ l < env.1.1.length,
      ∑ i ∈ Finset.range env.1.1.length, unitZ env.1 i * tabZ env.1 i j l =
        if j = l then ((clearDen env.1.1).1 : ℤ) * denR env.1 else 0 := by
  obtain ⟨c, ⟨⟩⟩ := env
  simp only [unitP, eval_forallLt, eval_call, eval_pair, eval_v0, eval_v1, eval_v2, eval_v3,
    eval_length, eval_fst, eval_intEq, eval_sumZ, eval_range, eval_intMul, eval_snd, eval_getD,
    eval_clearDenP, eval_tabZP, eval_cond, eval_natEq, eval_intOfNat, eval_denRP, eval_const,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, foldl_add_range]
  refine forall₂_congr fun j _ => forall₂_congr fun l _ => ?_
  by_cases h : j = l <;> simp [h, unitZ]

theorem eval_codeTestP (c : Code) : codeTestP.eval (c, ()) = codeTest c := by
  have hb : (c.1.length - 1) * (c.1.length * (c.1.length - 1) / 2) + 1 =
      (c.1.length - 1) * c.1.length.choose 2 + 1 := by rw [Nat.choose_two_right]
  have hid : ((commP.eval (c, ()) && (assoc_p.eval (c, ()) && unitP.eval (c, ())))) =
      decide (IdZ c) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, IdZ]
    exact and_congr (eval_commP (c, ())) (and_congr (eval_assocP (c, ())) (eval_unitP (c, ())))
  simp only [codeTestP, eval_and, eval_call, Expr.eval, eval_any, eval_range,
    eval_natAdd, eval_natMul, eval_natSub, eval_length, eval_fst, eval_natDiv,
    eval_candTestP, Mem.get]
  rw [hid, hb]
  rfl

theorem codeTestP_total : codeTestP.isTotal = true := by rfl

end Program

/-- **The function is computable.** -/
theorem codeTest_computable : Computable codeTest :=
  (SymPlGH.Algorithm.Language.computable_closed Program.codeTestP Program.codeTestP_total).of_eq
    fun c => Program.eval_codeTestP c

open SymPlGH.Decision.Run SymPlGH.Decision SymPlGH.Decision.MatrixCode in
/-- **The code of a presentation is a code**, so the function answers `true` at it. -/
theorem isCode_matrixCode {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hq : 0 < q) :
    IsCode (matrixCode P) := by
  refine ⟨isCodeFormat_matrixCode P hq, ?_⟩
  set F := P.field
  have hd : (matrixCode P).1.length = F.dimension := degree_matrixCode P
  have hval : ∀ (x : F.K) (l : ℕ) (hl : l < F.dimension),
      toRat ((valueCode F x).getD l (0, 1)) = F.coordinates x ⟨l, hl⟩ := by
    intro x l hl
    simp [valueCode, List.getD_eq_getElem?_getD, hl, ratCode, toRat_num_den]
  let b : Module.Basis (Fin (matrixCode P).1.length) ℚ F.K :=
    (coordBasis F).reindex (finCongr hd.symm)
  have hb : ∀ k, b k = basis F (Fin.cast hd k) := by
    intro k
    simp [b, coordBasis_apply]
  have hsum : ∀ x : F.K, ∑ l : Fin (matrixCode P).1.length,
      F.coordinates x (Fin.cast hd l) • basis F (Fin.cast hd l) = x := by
    intro x
    conv_rhs => rw [← sum_coordinates F x]
    exact Fintype.sum_equiv (finCongr hd) _ _ fun l => rfl
  refine ⟨F.K, inferInstance, inferInstance, b, fun i j => ?_, ?_⟩
  · have htab : ∀ l : Fin (matrixCode P).1.length, tabQ (matrixCode P) i j l =
        F.coordinates (basis F (Fin.cast hd i) * basis F (Fin.cast hd j)) (Fin.cast hd l) := by
      intro l
      have hi : (i : ℕ) < F.dimension := hd ▸ i.2
      have hj : (j : ℕ) < F.dimension := hd ▸ j.2
      rw [tabQ, productCode, lookup, productCode_matrixCode P hi hj, hval _ _ (hd ▸ l.2)]
      rfl
    simp only [htab, hb]
    rw [hsum]
  · have hu : ∀ l : Fin (matrixCode P).1.length, uQ (matrixCode P) l =
        F.coordinates 1 (Fin.cast hd l) := by
      intro l
      have hl : (l : ℕ) < F.dimension := hd ▸ l.2
      change toRat ((valueCode F 1).getD l (0, 1)) = _
      rw [hval _ _ hl]
      rfl
    simp only [hu, hb]
    exact hsum 1

/-- **Lemma 45.4** (whether a list is a code is decided). There is a total computable function on
finite lists of rational numbers whose value is `true` at the codes and `false` at every other
list. For a list with the format of a code, of degree `b`, it tests finitely many identities
between the numbers of the multiplication table and the coordinates of `1`, and then the
irreducibility over `ℚ` of at most `(b - 1) C(b, 2) + 1` polynomials of degree `b`: its value is
`true` exactly when the identities hold and one of the polynomials `charPoly c t`,
`t ≤ (b - 1) C(b, 2)`, each of degree `b`, is irreducible. -/
theorem lemma_45_4 : ∃ f : SymPlGH.Decision.Run.Code → Bool, Computable f ∧
    (∀ c, f c = true ↔ IsCode c) ∧
    (∀ c, SymPlGH.Decision.Run.IsCodeFormat c → (f c = true ↔ TableIdentities (tabQ c) (uQ c) ∧
      ∃ t ≤ (c.1.length - 1) * c.1.length.choose 2, Irreducible (charPoly c t))) ∧
    (∀ c t, (charPoly c t).natDegree = c.1.length) :=
  ⟨codeTest, codeTest_computable, codeTest_eq_true_iff,
    fun _ hc => codeTest_eq_true_iff_of_format hc, charPoly_natDegree⟩

end SymPlGH.Paper.CodeTest
