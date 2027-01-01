module

public import SymPlGH.Problem.Original.OriginalProportionalUniformity
public import SymPlGH.Problem.NormalizedProportionalQuotient

/-!
# Twin classes of one size, for every block without zero entry

Let `B` be a block placed between two domains of a typed language, with no
zero entry on these domains, and suppose that the language reaches a public
oracle that is not `#P`-hard. Two colours of one side are twins when their
rows (or columns) are proportional. Then all twin classes of one side have
the same number of colours, on either side.

No hypothesis on the absolute values of the entries is made. The library
proves the statement for zero-free blocks by specialising the entries to
roots of unity by a homomorphism that keeps the proportional rows
(`paidZeroFreeBlock_uniformProportionalClassSizes`); here it is restated for
the classes of the quotient by proportional rows, and an empty side is
allowed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ZeroFreeTwinClasses

open SymPlGH SymPlGH.TwoSorted PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

variable {q b u dt hostColours : ℕ}

/-- If one side of a matrix has no colour, any two rows are proportional,
so there is at most one twin class. -/
theorem proportionalRowClass_subsingleton_of_isEmpty {X Y : Type*} [IsEmpty Y]
    (A : Matrix X Y ℂ) (c c' : ProportionalRowClass A) : c = c' := by
  induction c using Quotient.inductionOn with
  | h x =>
    induction c' using Quotient.inductionOn with
    | h y => exact Quotient.sound ⟨1, one_ne_zero, fun a => isEmptyElim a⟩

/-- Any two twin classes of a matrix have the same number of colours when
the classes of the representatives do. -/
theorem proportionalRowClass_card_eq_of_representatives {X Y : Type*} [Fintype X]
    (A : Matrix X Y ℂ)
    (uniform : ∀ i j : X, Fintype.card {k : X // FlatRowsProportional A i k} =
      Fintype.card {k : X // FlatRowsProportional A j k})
    (c c' : ProportionalRowClass A) :
    Fintype.card {x : X // proportionalRowClassOf A x = c} =
      Fintype.card {x : X // proportionalRowClassOf A x = c'} := by
  rw [proportionalRowClass_fibre_card A c, proportionalRowClass_fibre_card A c']
  exact uniform _ _

/-- Twin classes of one size, left side. Let a block be placed from the row
domain to the column domain of a typed language, with no zero entry there,
and let the language reach a public oracle that is not `#P`-hard. Then any
two classes of proportional rows of the block have the same number of
colours. -/
theorem zeroFreeProportionalRowClasses_card_eq_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    ∀ c c' : ProportionalRowClass A,
      Fintype.card {x : D rowTag // proportionalRowClassOf A x = c} =
        Fintype.card {x : D rowTag // proportionalRowClassOf A x = c'} := by
  intro A c c'
  rcases isEmpty_or_nonempty (D colTag) with noColumn | someColumn
  · rw [proportionalRowClass_subsingleton_of_isEmpty A c c']
  rcases isEmpty_or_nonempty (D rowTag) with noRow | someRow
  · induction c using Quotient.inductionOn with
    | h x => exact isEmptyElim x
  obtain ⟨rows, _⟩ := paidZeroFreeBlock_uniformProportionalClassSizes host F M U D B T
    original rowTag colTag placed zeroFree available notHard
  exact proportionalRowClass_card_eq_of_representatives A rows c c'

/-- Twin classes of one size, right side: the same statement for the
classes of proportional columns, that is, of proportional rows of the
transpose. -/
theorem zeroFreeProportionalColumnClasses_card_eq_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    ∀ c c' : ProportionalRowClass Aᵀ,
      Fintype.card {x : D colTag // proportionalRowClassOf Aᵀ x = c} =
        Fintype.card {x : D colTag // proportionalRowClassOf Aᵀ x = c'} := by
  intro A c c'
  rcases isEmpty_or_nonempty (D rowTag) with noRow | someRow
  · rw [proportionalRowClass_subsingleton_of_isEmpty Aᵀ c c']
  rcases isEmpty_or_nonempty (D colTag) with noColumn | someColumn
  · induction c using Quotient.inductionOn with
    | h x => exact isEmptyElim x
  obtain ⟨_, columns⟩ := paidZeroFreeBlock_uniformProportionalClassSizes host F M U D B T
    original rowTag colTag placed zeroFree available notHard
  exact proportionalRowClass_card_eq_of_representatives Aᵀ columns c c'

end SymPlGH.Paper.ZeroFreeTwinClasses
