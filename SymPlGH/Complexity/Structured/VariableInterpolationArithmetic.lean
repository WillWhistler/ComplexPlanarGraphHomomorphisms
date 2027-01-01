module

public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.RationalListProduct
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Exact scalar arithmetic for variable-size interpolation

The Lagrange recovery formula uses binary natural indices as rational
nodes and one rational factor for every pair of distinct indices. These
fixed-size operations are compiled here; list enumeration, filtering,
products and sums are separate machine obligations.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Convert a canonical binary natural to an exact canonical rational. -/
noncomputable def naturalToRational :
    Program ℕ ℚ natBitEncoding ratBitEncoding :=
  (rationalNormalize.comp
    (naturalToInteger.fanout
      (constant natBitEncoding natBitEncoding 1))).transport
        (fun value => (value : ℚ))
        (by
          intro value
          simp [Rat.mkRat_one])

/-- The program casts a natural number to a rational. -/
@[simp] theorem naturalToRational_run (value : ℕ) :
    naturalToRational.run value = (value : ℚ) :=
  rfl

/-- One factor of the Lagrange basis polynomial evaluated at `−1` on
consecutive integer nodes. Applications omit pairs with equal indices. -/
noncomputable def lagrangeNegOneFactor :
    Program (ℕ × ℕ) ℚ
      (prodBitEncoding natBitEncoding natBitEncoding)
      ratBitEncoding := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let first := projectFirst natBitEncoding natBitEncoding
  let second := projectSecond natBitEncoding natBitEncoding
  let firstRat := naturalToRational.comp first
  let secondRat := naturalToRational.comp second
  let negativeOne := constant pairEncoding ratBitEncoding (-1)
  let numerator := rationalSubtraction.comp
    (negativeOne.fanout secondRat)
  let denominator := rationalSubtraction.comp
    (firstRat.fanout secondRat)
  exact (rationalDivision.comp
    (numerator.fanout denominator)).transport
      (fun pair =>
        ((-1 : ℚ) - (pair.2 : ℚ)) /
          ((pair.1 : ℚ) - (pair.2 : ℚ)))
      (by rintro ⟨leftIndex, rightIndex⟩;
          simp [firstRat, secondRat,
            numerator, denominator, negativeOne, first, second,
            projectFirst_run, projectSecond_run])

/-- The program computes the Lagrange factor `(-1 - j) / (i - j)`. -/
@[simp] theorem lagrangeNegOneFactor_run
    (first second : ℕ) :
    lagrangeNegOneFactor.run (first, second) =
      ((-1 : ℚ) - (second : ℚ)) /
        ((first : ℚ) - (second : ℚ)) :=
  rfl

/-- Emit no factor on the diagonal and one exact rational factor for
every off-diagonal pair. -/
noncomputable def lagrangeFactorEntry :
    Program (ℕ × ℕ) (List ℚ)
      (prodBitEncoding natBitEncoding natBitEncoding)
      (listBitEncoding ratBitEncoding) := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let listEncoding := listBitEncoding ratBitEncoding
  let diagonal := equal
  let empty := constant pairEncoding listEncoding []
  let singleton :=
    (singletonFramedList ratBitEncoding).comp
      lagrangeNegOneFactor
  exact (selectByBool listEncoding).comp
    (diagonal.fanout (empty.fanout singleton))

/-- The program returns the Lagrange factor for distinct nodes and nothing for equal ones. -/
@[simp] theorem lagrangeFactorEntry_run
    (first second : ℕ) :
    lagrangeFactorEntry.run (first, second) =
      if first = second then [] else
        [((-1 : ℚ) - (second : ℚ)) /
          ((first : ℚ) - (second : ℚ))] := by
  simp [lagrangeFactorEntry]

/-- One Lagrange weight from an indexed list of nodes. A retained-index
framed-row machine forms the factors; flattening removes the diagonal;
the input-length rational product computes the exact weight. -/
noncomputable def lagrangeWeightProgram :
    Program (ℕ × List ℕ) ℚ
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding))
      ratBitEncoding :=
  rationalListProduct.comp
    ((flattenFramedList ratBitEncoding).comp
      (retainedWordRow lagrangeFactorEntry))

/-- The program computes the Lagrange weight of a node at `-1` as the product of its factors. -/
@[simp] theorem lagrangeWeightProgram_run
    (index : ℕ) (nodes : List ℕ) :
    lagrangeWeightProgram.run (index, nodes) =
      ((nodes.map fun node =>
        if index = node then [] else
          [((-1 : ℚ) - (node : ℚ)) /
            ((index : ℚ) - (node : ℚ))]).flatten).prod := by
  simp [lagrangeWeightProgram]

/-- Exact Lagrange evaluation at `−1` from a framed list of sample
values. The list itself supplies the dimension and all index markers;
no binary-encoded dimension is trusted to pay for a large output. -/
noncomputable def lagrangeNegOneRecovery :
    Program (List ℚ) ℚ
      (listBitEncoding ratBitEncoding) ratBitEncoding := by
  let indexedEncoding :=
    prodBitEncoding natBitEncoding ratBitEncoding
  let nodeRowEncoding := listBitEncoding natBitEncoding
  let indexed := enumerateFramedList ratBitEncoding
  let nodes := (mapFramedList
    (projectFirst natBitEncoding ratBitEncoding)).comp indexed
  let context := nodes.fanout indexed
  let entryEncoding :=
    prodBitEncoding nodeRowEncoding indexedEncoding
  let nodeRow := projectFirst nodeRowEncoding indexedEncoding
  let entry := projectSecond nodeRowEncoding indexedEncoding
  let index :=
    (projectFirst natBitEncoding ratBitEncoding).comp entry
  let answer :=
    (projectSecond natBitEncoding ratBitEncoding).comp entry
  let weight := lagrangeWeightProgram.comp
    (index.fanout nodeRow)
  let product := rationalMultiplication.comp
    (answer.fanout weight)
  exact rationalListSum.comp
    ((retainedWordRow product).comp context)

end SymPlGH.Complexity.Structured
