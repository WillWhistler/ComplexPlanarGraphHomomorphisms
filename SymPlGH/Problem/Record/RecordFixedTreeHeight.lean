module

public import SymPlGH.Problem.Record.RecordFixedTree
public import SymPlGH.Problem.Record.RecordMessageHeight

/-!
# Shared coordinate bounds on actual fixed-table completions

Every original message uses the fixed coefficient alphabet. One common
denominator and one common numerator base work for all trees, admitted
lists and individual completions of those trees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.FixedRecordTables

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured
open scoped Classical BigOperators

variable {d width : ℕ} (P : Presentation d)
variable {Local Leaf Unary Binary : Type} [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (tables : FixedRecordTables P.K Local Leaf Unary Binary width)

/-- The finite list of coefficients of all nonleaf stencils. -/
def contractionCoefficients : Finset P.K :=
  (Finset.univ.image fun e : Unary × Local × Fin width × Fin width =>
    tables.unary e.1 e.2.1 e.2.2.1 e.2.2.2) ∪
  (Finset.univ.image fun e : Binary × Local × Fin width × Fin width × Fin width =>
    tables.binary e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)

/-- Leaf values and the neutral unary scalar use this coordinate alphabet. -/
def initialCoordinates : Finset ℚ :=
  (Finset.univ.image fun e : Leaf × Local × Fin width × Fin P.dimension =>
    P.coordinates (tables.leaf e.1 e.2.1 e.2.2.1) e.2.2.2) ∪
  Finset.univ.image (P.coordinates (1 : P.K))

omit [Fintype Leaf] in
private theorem unary_mem_coefficients (tag : Unary) (choice : Local) (i j : Fin width) :
    tables.unary tag choice i j ∈ tables.contractionCoefficients P := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(tag, choice, i, j), Finset.mem_univ _, rfl⟩

omit [Fintype Leaf] in
private theorem binary_mem_coefficients (tag : Binary) (choice : Local) (i j k : Fin width) :
    tables.binary tag choice i j k ∈ tables.contractionCoefficients P := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(tag, choice, i, j, k), Finset.mem_univ _, rfl⟩

omit [Fintype Unary] [Fintype Binary] in
private theorem leaf_mem_initial (tag : Leaf) (choice : Local) (i : Fin width) (j : Fin P.dimension) :
    P.coordinates (tables.leaf tag choice i) j ∈ tables.initialCoordinates P := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(tag, choice, i, j), Finset.mem_univ _, rfl⟩

omit [Fintype Unary] [Fintype Binary] in
private theorem one_mem_initial (j : Fin P.dimension) :
    P.coordinates (1 : P.K) j ∈ tables.initialCoordinates P := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-- The base of the common denominator bound on the messages of the actual completions. -/
def messageDenominatorBase : ℕ :=
  contractionDenominator P (tables.contractionCoefficients P)
    (commonDenominator (tables.initialCoordinates P))

def leafFactor : ℕ :=
  commonNumeratorBound (tables.initialCoordinates P) *
    (commonDenominator P.structureValues *
      commonDenominator (P.heightValues (tables.contractionCoefficients P)))

/-- The base of the numerator bound on the messages of the actual completions. -/
def messageNumeratorBase : ℕ :=
  max (tables.leafFactor P)
    (max
      (contractionNumeratorFactor P (tables.contractionCoefficients P)
        (commonDenominator (tables.initialCoordinates P)) width)
      (contractionNumeratorFactor P (tables.contractionCoefficients P)
        (commonDenominator (tables.initialCoordinates P)) (width * width)))

private theorem initial_coordinate_bound (x : P.K)
    (inside : ∀ i, P.coordinates x i ∈ tables.initialCoordinates P) :
    P.CoordinateBound (tables.messageDenominatorBase P) (tables.messageNumeratorBase P) x :=
  coordinateBound_contractionLeaf P (tables.contractionCoefficients P)
    (tables.initialCoordinates P) (tables.messageNumeratorBase P) x inside (le_max_left _ _)

/-- The denominator and numerator exponents grow with the tree's size,
including the extra constant scalar in each unary contraction. -/
theorem coordinateBound_treeMessage (tree : FixedRecordTree Local Leaf Unary Binary) :
    ∀ (assignment : tree.Completion) (i : Fin width),
      P.CoordinateBound (tables.messageDenominatorBase P ^ tree.heightCost)
        (tables.messageNumeratorBase P ^ tree.heightCost) (tree.message tables assignment i) := by
  let D := tables.messageDenominatorBase P
  let B := tables.messageNumeratorBase P
  let coefficients := tables.contractionCoefficients P
  let extra := commonDenominator (tables.initialCoordinates P)
  have extraPositive : 0 < extra := commonDenominator_pos _
  have unitBound : P.CoordinateBound (D ^ 1) (B ^ 1) (1 : P.K) := by
    simpa only [pow_one] using initial_coordinate_bound P tables 1 (one_mem_initial P tables)
  induction tree with
  | leaf tag choices =>
      intro assignment i
      have bound := initial_coordinate_bound P tables (tables.leaf tag assignment.val i)
        (leaf_mem_initial P tables tag assignment.val i)
      simpa only [FixedRecordTree.heightCost, pow_one, FixedRecordTree.message] using bound
  | unary tag choices child ih =>
      intro assignment i
      let terms := (Finset.univ : Finset (Fin width))
      have budget : contractionNumeratorFactor P coefficients extra terms.card ≤ B := by
        dsimp only [terms]
        rw [Finset.card_univ, Fintype.card_fin]
        exact (le_max_left _ _).trans (le_max_right _ _)
      have bound := coordinateBound_contraction P terms
        (child.message tables assignment.2) (fun _ => (1 : P.K))
        (tables.unary tag assignment.1.val i) coefficients extra B child.heightCost 1 extraPositive
        (fun j _ => unary_mem_coefficients P tables tag assignment.1.val i j) budget
        (fun j _ => ih assignment.2 j) (fun _ _ => unitBound)
      change P.CoordinateBound (contractionDenominator P coefficients extra ^ (child.heightCost + 2))
        (B ^ (child.heightCost + 2)) (tables.unaryMap tag assignment.1.val (child.message tables assignment.2) i)
      simpa only [unaryMap_apply, mul_one, Nat.add_assoc, Nat.reduceAdd, terms] using bound
  | binary tag choices left right ihLeft ihRight =>
      intro assignment i
      let terms := (Finset.univ : Finset (Fin width × Fin width))
      have budget : contractionNumeratorFactor P coefficients extra terms.card ≤ B := by
        dsimp only [terms]
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact coordinateBound_contraction P terms
        (fun p => left.message tables assignment.2.1 p.1)
        (fun p => right.message tables assignment.2.2 p.2)
        (fun p => tables.binary tag assignment.1.val i p.1 p.2)
        coefficients extra B left.heightCost right.heightCost extraPositive
        (fun p _ => binary_mem_coefficients P tables tag assignment.1.val i p.1 p.2) budget
        (fun p _ => ihLeft assignment.2.1 p.1) (fun p _ => ihRight assignment.2.2 p.2)

/-- A fixed affine bound in the number of original physical node frames. -/
def treeMessageBitBound (nodes : ℕ) : ℕ :=
  2 * (width * (2 * (P.dimension *
    (3 * (2 * nodes * (Nat.size (tables.messageDenominatorBase P) +
      Nat.size (tables.messageNumeratorBase P)) + 3) + 4) + 1) + 1) + 1)

/-- Tree messages have size bounded by the tree message bit bound. -/
theorem treeMessage_size_le (tree : FixedRecordTree Local Leaf Unary Binary)
    (assignment : tree.Completion) :
    (homogeneousFinitePiEncoding P.bitEncoding width).size (tree.message tables assignment) ≤
      tables.treeMessageBitBound P tree.postorder.length := by
  have bound := messageSize_le_of_coordinatePowers P (tree.message tables assignment)
    (tables.messageDenominatorBase P) (tables.messageNumeratorBase P) tree.heightCost
    (coordinateBound_treeMessage P tables tree assignment)
  rw [FixedRecordTree.postorder_length]
  apply bound.trans
  unfold treeMessageBitBound
  gcongr
  exact tree.heightCost_le

/-- Affine size bound for a roster with at most `width` original completion rows. -/
def treeRosterBitBound (symbolSize nodes : ℕ) : ℕ :=
  2 * (width * (4 * (nodes * (symbolSize + 1) + 1) + tables.treeMessageBitBound P nodes + 2) + 1)

/-- A completion roster with at most `width` rows has bit size bounded by the tree roster bit
    bound. -/
theorem treeRoster_size_le (tree : FixedRecordTree Local Leaf Unary Binary)
    (localBits : BitEncoding Local) (symbolSize : ℕ)
    (symbolBound : ∀ s, localBits.size s ≤ symbolSize)
    (rows : List (WitnessMessage P.K (List Local) width))
    (roster : CompletionRoster tree.completionWord (tree.message tables) rows)
    (count : rows.length ≤ width) :
    (listBitEncoding (prodBitEncoding (listBitEncoding localBits)
      (homogeneousFinitePiEncoding P.bitEncoding width))).size rows ≤
        tables.treeRosterBitBound P symbolSize tree.postorder.length := by
  let messageBits := homogeneousFinitePiEncoding P.bitEncoding width
  let labelBits := listBitEncoding localBits
  let rowBits := prodBitEncoding labelBits messageBits
  let bound := 4 * (tree.postorder.length * (symbolSize + 1) + 1) +
    tables.treeMessageBitBound P tree.postorder.length + 1
  have single (row : WitnessMessage P.K (List Local) width) (hrow : row ∈ rows) :
      rowBits.size row ≤ bound := by
    obtain ⟨assignment, rfl⟩ := roster.realizes row hrow
    have hword := listBitEncoding_size_le localBits (tree.completionWord assignment) symbolSize
      (fun s _ => symbolBound s)
    rw [FixedRecordTree.completionWord_length, ← FixedRecordTree.postorder_length] at hword
    have hmessage := treeMessage_size_le P tables tree assignment
    simp only [rowBits, prodBitEncoding_size, bound]
    change 2 * labelBits.size (tree.completionWord assignment) + 1 +
      messageBits.size (tree.message tables assignment) ≤ _
    dsimp only [labelBits, messageBits]
    omega
  exact (listBitEncoding_size_le rowBits rows bound single).trans
    (by simpa only [treeRosterBitBound, bound, Nat.add_assoc] using
      Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right (bound + 1) count) 1))

end SymPlGH.Record.FixedRecordTables
