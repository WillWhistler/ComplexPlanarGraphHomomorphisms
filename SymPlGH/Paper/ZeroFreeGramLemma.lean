module

public import SymPlGH.Problem.Paid.PaidWeightedGramCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram lemma, for every block without zero entry

Let `B` be a block placed between two domains of a typed language, with no
zero entry on these domains, and suppose that the language reaches a public
oracle that is not `#P`-hard. Write `B B*` for the Gram matrix of the rows,
and `G(x, y) = (B B*)(x, y) / (‖B_x‖ ‖B_y‖)` for the Gram matrix divided by its
diagonal (`unitNormalizedRowGram`). The Gram classes are the connected
components of the support of `B B*`.

* `GramPhases`: there are numbers `ψ_x` of absolute value one with
  `(B B*)(x, y) = ψ_x · |(B B*)(x, y)| · conj ψ_y` for all `x, y`; outside a
  Gram class both sides vanish, so this is the statement on each Gram class.
* `GramIsingProduct`: the support of `B B*` is an equivalence relation, so
  its classes are the Gram classes and every entry of `B B*` inside a Gram
  class is nonzero; on each Gram class the twin classes (classes of
  proportional rows) are in bijection with the bit vectors of some length
  `e`, and `|G(x, y)|` is the Ising product `∏_l ϱ_l ^ [i(x)_l ≠ i(y)_l]` of
  couplings `ϱ_l` in the open interval `(0, 1)`.

Both hold for the rows (`zeroFreeRowGram_structure_of_notHard`) and for the
columns (`zeroFreeColumnGram_structure_of_notHard`). They are read off the
library's normalized component chart (`NormalizedGramComponentChart`), whose
existence for a zero-free block is `paidZeroFreeBlock_rowGramStructure`.
-/

noncomputable section

namespace SymPlGH.Paper.ZeroFreeGramLemma

open SymPlGH SymPlGH.TwoSorted PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

/-- The phase clause of the Gram lemma: the Gram matrix of the rows of `A`
is `ψ_x · |(A A*)(x, y)| · conj ψ_y` with numbers `ψ_x` of absolute value
one. -/
def GramPhases {X Y : Type*} [Fintype Y] (A : Matrix X Y ℂ) : Prop :=
  ∃ ψ : X → ℂ, (∀ x, ‖ψ x‖ = 1) ∧
    ∀ x y, (A * Aᴴ) x y = ψ x * (‖(A * Aᴴ) x y‖ : ℂ) * star (ψ y)

/-- The Ising clause of the Gram lemma. `gramClass` numbers the Gram
classes: two rows have a nonzero Gram entry exactly when they lie in one
class. On the class `s`, `index s` is constant exactly on the twin classes
and onto the bit vectors of length `dimension s`, so it is a bijection of the
twin classes of `s` with these bit vectors; and the absolute value of the
Gram matrix divided by its diagonal is the Ising product of the couplings
`coupling s`, all in `(0, 1)`. -/
def GramIsingProduct {X Y : Type*} [Fintype Y] (A : Matrix X Y ℂ) : Prop :=
  ∃ (count : ℕ) (gramClass : X → Fin count) (dimension : Fin count → ℕ)
    (coupling : ∀ s, Fin (dimension s) → ℝ)
    (index : ∀ s, {x : X // gramClass x = s} → PlanarHom.Boolean.Cube (dimension s)),
    Function.Surjective gramClass ∧
    (∀ x y, (A * Aᴴ) x y ≠ 0 ↔ gramClass x = gramClass y) ∧
    (∀ s l, 0 < coupling s l ∧ coupling s l < 1) ∧
    (∀ s, Function.Surjective (index s)) ∧
    (∀ s x y, index s x = index s y ↔ FlatRowsProportional A x.val y.val) ∧
    ∀ s x y, ‖unitNormalizedRowGram A x.val y.val‖ =
      PlanarHom.Boolean.tensor (coupling s) (index s x) (index s y)

section Chart

variable {X Y : Type} [Fintype Y]

/-- The length of a row, as a complex number. -/
private def amplitude (A : Matrix X Y ℂ) (x : X) : ℂ :=
  (Real.sqrt (rowSquaredNorm A x) : ℂ)

private theorem norm_amplitude (A : Matrix X Y ℂ) (x : X) :
    ‖amplitude A x‖ = Real.sqrt (rowSquaredNorm A x) :=
  Complex.norm_of_nonneg (Real.sqrt_nonneg _)

/-- The phases of a normalized component chart are phases of the Gram
matrix itself, since the two differ by the positive row lengths. -/
theorem gramPhases_of_chart (A : Matrix X Y ℂ) (live : ∀ x, ∃ y, A x y ≠ 0)
    (C : NormalizedGramComponentChart A) : GramPhases A := by
  refine ⟨C.phase, C.phaseNorm, fun x y => ?_⟩
  have factor := originalGram_amplitude_factor A live x y
  change (A * Aᴴ) x y = amplitude A x * unitNormalizedRowGram A x y * amplitude A y at factor
  have size : ‖(A * Aᴴ) x y‖ =
      Real.sqrt (rowSquaredNorm A x) * ‖unitNormalizedRowGram A x y‖ *
        Real.sqrt (rowSquaredNorm A y) := by
    rw [factor, norm_mul, norm_mul, norm_amplitude, norm_amplitude]
  have phased := C.phased x y
  calc (A * Aᴴ) x y
      = amplitude A x * (C.phase x * (‖unitNormalizedRowGram A x y‖ : ℂ) * star (C.phase y)) *
          amplitude A y := by rw [factor, ← phased]
    _ = _ := by
      rw [size]
      simp only [amplitude, Complex.ofReal_mul]
      ring

omit [Fintype Y] in
private theorem part_eq_of_component_eq {A : Matrix X Y ℂ} [Fintype Y]
    (C : NormalizedGramComponentChart A) {x : X} {s : Fin C.count} (h : C.component x = s) :
    C.part (proportionalRowClassOf A x) = s := h

/-- The cube coordinates of a normalized component chart give the Ising
clause, with the Gram classes as the components of the chart. -/
theorem gramIsingProduct_of_chart (A : Matrix X Y ℂ) (live : ∀ x, ∃ y, A x y ≠ 0)
    (C : NormalizedGramComponentChart A) : GramIsingProduct A := by
  let index (s : Fin C.count) (x : {x : X // C.component x = s}) :
      PlanarHom.Boolean.Cube (C.dimension s) :=
    (C.coordinates s).symm ⟨proportionalRowClassOf A x.val, part_eq_of_component_eq C x.property⟩
  refine ⟨C.count, C.component, C.dimension, C.parameter, index,
    C.component_surjective, fun x y => ?_, C.parameterStrict, fun s => ?_,
    fun s x y => ?_, fun s x y => ?_⟩
  · exact (unitNormalizedRowGram_ne_zero_iff A live x y).symm.trans (C.support x y)
  · intro i
    let c := C.coordinates s i
    have back : proportionalRowClassOf A (Quotient.out c.val) = c.val :=
      proportionalRowClassOf_out A c.val
    have onClass : C.component (Quotient.out c.val) = s := by
      change C.part (proportionalRowClassOf A (Quotient.out c.val)) = s
      rw [back]
      exact c.property
    refine ⟨⟨Quotient.out c.val, onClass⟩, ?_⟩
    exact (C.coordinates s).symm_apply_eq.mpr (Subtype.ext back)
  · exact (C.coordinates s).symm.injective.eq_iff.trans (Subtype.mk_eq_mk.trans Quotient.eq)
  · rw [unitNormalizedRowGram_norm_eq_classNorm A live, ← C.quotientNorm s]
    simp only [index, Equiv.apply_symm_apply]

end Chart

variable {q b u dt hostColours : ℕ}

/-- The Gram lemma, left side. Let a block be placed from the row domain to
the column domain of a typed language, with no zero entry there and both
domains nonempty, and let the language reach a public oracle that is not
`#P`-hard. Then the Gram matrix of the rows has phases of absolute value one
(`GramPhases`), and on each Gram class the Gram matrix divided by its diagonal
has absolute values forming an Ising product over the twin classes with
couplings in `(0, 1)` (`GramIsingProduct`). -/
theorem zeroFreeRowGram_structure_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    GramPhases A ∧ GramIsingProduct A := by
  intro A
  obtain ⟨C⟩ : Nonempty (NormalizedGramComponentChart A) := by
    convert (paidZeroFreeBlock_rowGramStructure host F M U D B T original
      rowTag colTag placed zeroFree available notHard).2.2
  have live (x : D rowTag) : ∃ y : D colTag, A x y ≠ 0 :=
    ⟨Classical.choice inferInstance,
      (map_ne_zero F.complexEmbedding).mpr (zeroFree x (Classical.choice inferInstance))⟩
  exact ⟨gramPhases_of_chart A live C, gramIsingProduct_of_chart A live C⟩

/-- The Gram lemma, right side: the same statement for the columns, that
is, for the rows of the transpose, whose Gram matrix is `Bᵀ conj B`. -/
theorem zeroFreeColumnGram_structure_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    GramPhases Aᵀ ∧ GramIsingProduct Aᵀ := by
  intro A
  let N := appendOne M (M original)ᵀ
  let NB := appendOne B (fun x y => B original y x)
  let reversed := Fin.last b
  have reversedPlaced : NB reversed colTag rowTag := by
    simpa only [NB, reversed, appendOne_aux] using placed
  have reversedZeroFree (j : D colTag) (i : D rowTag) : N reversed j.val i.val ≠ 0 := by
    simpa only [N, reversed, appendOne_aux, Matrix.transpose_apply] using zeroFree i j
  have query := available.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    F.planarHomBasis M U D B T original colTag)
  have left := zeroFreeRowGram_structure_of_notHard host F N U D NB T reversed colTag rowTag
    reversedPlaced reversedZeroFree query notHard
  let A' : Matrix (D colTag) (D rowTag) ℂ := fun j i => F.complexEmbedding (N reversed j.val i.val)
  have read : A' = Aᵀ := by
    funext j i
    simp only [A', N, reversed, appendOne_aux, Matrix.transpose_apply]
    rfl
  change GramPhases A' ∧ GramIsingProduct A' at left
  rw [read] at left
  exact left

/-- The normalized component chart of the rows of a zero-free block, under
the hypotheses of the Gram lemma: the form in which the library states it. -/
theorem zeroFreeRowGram_normalizedChart_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    Nonempty (NormalizedGramComponentChart A) := by
  intro A
  convert (paidZeroFreeBlock_rowGramStructure host F M U D B T original rowTag colTag placed
    zeroFree available notHard).2.2

/-- The normalized component chart of the columns of a zero-free block,
that is, of the rows of its transpose. -/
theorem zeroFreeColumnGram_normalizedChart_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    Nonempty (NormalizedGramComponentChart Aᵀ) := by
  intro A
  let N := appendOne M (M original)ᵀ
  let NB := appendOne B (fun x y => B original y x)
  let reversed := Fin.last b
  have reversedPlaced : NB reversed colTag rowTag := by
    simpa only [NB, reversed, appendOne_aux] using placed
  have reversedZeroFree (j : D colTag) (i : D rowTag) : N reversed j.val i.val ≠ 0 := by
    simpa only [N, reversed, appendOne_aux, Matrix.transpose_apply] using zeroFree i j
  have query := available.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    F.planarHomBasis M U D B T original colTag)
  have left := zeroFreeRowGram_normalizedChart_of_notHard host F N U D NB T reversed colTag
    rowTag reversedPlaced reversedZeroFree query notHard
  let A' : Matrix (D colTag) (D rowTag) ℂ := fun j i => F.complexEmbedding (N reversed j.val i.val)
  have read : A' = Aᵀ := by
    funext j i
    simp only [A', N, reversed, appendOne_aux, Matrix.transpose_apply]
    rfl
  change Nonempty (NormalizedGramComponentChart A') at left
  rw [read] at left
  exact left

end SymPlGH.Paper.ZeroFreeGramLemma
