module

public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Printing the graph from solved coupon counts

A false support flag retains one original edge. Every support slot
adds its prescribed coupon count multiplied by the fixed bundle
width. The count bound is fixed by the palette and pays for the unary
copy rows needed by the plane graph printer. A variable bundle width
is represented in unary.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity.Structured

/-- One bounded number of coupons for each literal support occurrence. -/
abbrev CouponCountInput (bound : ℕ) :=
  {input : FlaggedPlaneInput × List ℕ //
    input.2.length = input.1.val.1.val.edges.length ∧
    ∀ count ∈ input.2, count ≤ bound}

abbrev TwoSortedCouponCountQuery.N := natBitEncoding
open TwoSortedCouponCountQuery
abbrev U_twoSortedCouponCountQuery := unaryNatBitEncoding
abbrev Flag_twoSortedCouponCountQuery := boolBitEncoding
abbrev TwoSortedCouponCountQuery.Values := listBitEncoding N
private abbrev Flags := listBitEncoding Flag_twoSortedCouponCountQuery
abbrev FlagCount := prodBitEncoding Flag_twoSortedCouponCountQuery N

/-- The bit encoding of `CouponCountInput bound`. -/
def couponCountBits (bound : ℕ) : BitEncoding (CouponCountInput bound) :=
  (prodBitEncoding flaggedPlaneInputBits Values).restrict
    (fun input => input.2.length = input.1.val.1.val.edges.length ∧
      ∀ count ∈ input.2, count ≤ bound)

variable {bound : ℕ}

/-- The coupon count at an edge of a coupon count input. -/
def CouponCountInput.countAt (input : CouponCountInput bound)
    (e : Fin input.val.1.val.1.val.edges.length) : ℕ :=
  input.val.2.get (Fin.cast input.property.1.symm e)

def copiesFor (width : ℕ) (input : Bool × ℕ) : ℕ :=
  (if input.1 then 0 else 1) + width * input.2

/-- The edge multiplicity input printing each edge as a bundle determined by its coupon count and
    the width. -/
def CouponCountInput.bundleMultiplicities (input : CouponCountInput bound)
    (width : ℕ) : EdgeMultiplicityInput :=
  ⟨(input.val.1.val.1, (input.val.1.val.2.zip input.val.2).map (copiesFor width)), by
    simp only [List.length_map, List.length_zip, input.property.1, input.val.1.property, min_self]⟩

def couponCopyRowProgram (bound : ℕ) :
    Program (ℕ × (Bool × ℕ)) ℕ (prodBitEncoding U_twoSortedCouponCountQuery FlagCount) U_twoSortedCouponCountQuery := by
  let input := prodBitEncoding U_twoSortedCouponCountQuery FlagCount
  let width := projectFirst U_twoSortedCouponCountQuery FlagCount
  let entry := projectSecond U_twoSortedCouponCountQuery FlagCount
  let flag := (projectFirst Flag_twoSortedCouponCountQuery N).comp entry
  let count := (projectSecond Flag_twoSortedCouponCountQuery N).comp entry
  let base := (ofFiniteDomain Flag_twoSortedCouponCountQuery U_twoSortedCouponCountQuery (fun marked => if marked then 0 else 1)).comp flag
  let unaryCount := boundedBinaryToUnary.comp (count.fanout (constant input U_twoSortedCouponCountQuery bound))
  let extra := mulUnary.comp (width.fanout unaryCount)
  exact addUnary.comp (base.fanout extra)

theorem couponCopyRowProgram_run (bound width : ℕ) (row : Bool × ℕ)
    (hbound : row.2 ≤ bound) :
    (couponCopyRowProgram bound).run (width, row) = copiesFor width row := by
  change (if row.1 then 0 else 1) + width * min row.2 bound = _
  rw [min_eq_left hbound]
  rfl

/-- Read the solved incidence row and print the multiplicities at
the same edge positions of the plane support. The source pays for
the bundle width in unary. -/
def couponMultiplicityVariableWidthProgram (bound : ℕ) :
    Program (CouponCountInput bound × ℕ) EdgeMultiplicityInput
      (prodBitEncoding (couponCountBits bound) U_twoSortedCouponCountQuery) edgeMultiplicityBits := by
  let valid : FlaggedPlaneInput × List ℕ → Prop :=
    fun input => input.2.length = input.1.val.1.val.edges.length ∧
      ∀ count ∈ input.2, count ≤ bound
  let input := projectFirst (couponCountBits bound) U_twoSortedCouponCountQuery
  let width := projectSecond (couponCountBits bound) U_twoSortedCouponCountQuery
  let support := ((projectFirst flaggedPlaneInputBits Values).restrictInput (predicate := valid)).comp input
  let counts := ((projectSecond flaggedPlaneInputBits Values).restrictInput (predicate := valid)).comp input
  let flags := flaggedFlagsProgram.comp support
  let graph := flaggedGraphProgram.comp support
  let zipped := (zipFramedListsWithDefault Flag_twoSortedCouponCountQuery N 0).comp (flags.fanout counts)
  let printed := (retainedWordRow (couponCopyRowProgram bound)).comp (width.fanout zipped)
  let raw := graph.fanout printed
  have heq (input : CouponCountInput bound × ℕ) :
      raw.run input = (input.1.bundleMultiplicities input.2).val := by
    have hz : zipped.run input = input.1.val.1.val.2.zip input.1.val.2 := by
      change (zipFramedListsWithDefault Flag_twoSortedCouponCountQuery N 0).run
        (input.1.val.1.val.2, input.1.val.2) = _
      exact zipFramedListsWithDefault_eq_zip_of_length_eq Flag_twoSortedCouponCountQuery N 0 _ _
        (input.1.val.1.property.trans input.1.property.1.symm)
    change (input.1.val.1.val.1,
      (zipped.run input).map (fun row => (couponCopyRowProgram bound).run (input.2, row))) = _
    rw [hz]
    refine Prod.ext rfl ?_
    change (input.1.val.1.val.2.zip input.1.val.2).map
        (fun row => (couponCopyRowProgram bound).run (input.2, row)) =
      (input.1.val.1.val.2.zip input.1.val.2).map (copiesFor input.2)
    apply List.map_congr_left
    rintro ⟨flag, count⟩ h
    exact couponCopyRowProgram_run bound input.2 _ (input.1.property.2 _ (List.of_mem_zip h).2)
  exact (raw.transport
      (fun input : CouponCountInput bound × ℕ => (input.1.bundleMultiplicities input.2).val)
      heq).certifyOutput (fun input => (input.1.bundleMultiplicities input.2).property)

/-- Running `couponMultiplicityVariableWidthProgram` on `(input, width)` returns
    `input.bundleMultiplicities width`. -/
@[simp] theorem couponMultiplicityVariableWidthProgram_run (bound width : ℕ)
    (input : CouponCountInput bound) :
    (couponMultiplicityVariableWidthProgram bound).run (input, width) =
      input.bundleMultiplicities width := by
  apply Subtype.ext
  rfl

/-- Print multiplicities for a width fixed by the presentation. -/
def couponMultiplicityProgram (bound width : ℕ) :
    Program (CouponCountInput bound) EdgeMultiplicityInput
      (couponCountBits bound) edgeMultiplicityBits :=
  (couponMultiplicityVariableWidthProgram bound).comp
    ((Program.identity (couponCountBits bound)).fanout (constant (couponCountBits bound) U_twoSortedCouponCountQuery width))

/-- Running `couponMultiplicityProgram` on `input` returns `input.bundleMultiplicities width`. -/
@[simp] theorem couponMultiplicityProgram_run (bound width : ℕ) (input : CouponCountInput bound) :
    (couponMultiplicityProgram bound width).run input = input.bundleMultiplicities width := by
  apply Subtype.ext
  rfl

/-- Emit the ordinary query at a source-paid unary bundle width. -/
def couponCountVariableWidthQueryProgram (bound : ℕ) :
    Program (CouponCountInput bound × ℕ) PlaneInput
      (prodBitEncoding (couponCountBits bound) U_twoSortedCouponCountQuery) publicInputBits :=
  countedReplicationProgram.comp (couponMultiplicityVariableWidthProgram bound)

/-- Running `couponCountVariableWidthQueryProgram` on `(input, width)` returns
    `(input.bundleMultiplicities width).expanded`. -/
@[simp] theorem couponCountVariableWidthQueryProgram_run (bound width : ℕ)
    (input : CouponCountInput bound) :
    (couponCountVariableWidthQueryProgram bound).run (input, width) =
      (input.bundleMultiplicities width).expanded := rfl

/-- Emit the actual ordinary query for the solved coupon counts. -/
def couponCountQueryProgram (bound width : ℕ) :
    Program (CouponCountInput bound) PlaneInput (couponCountBits bound) publicInputBits :=
  countedReplicationProgram.comp (couponMultiplicityProgram bound width)

/-- The query program writes the input with each edge bundled by its coupon count. -/
@[simp] theorem couponCountQueryProgram_run (bound width : ℕ) (input : CouponCountInput bound) :
    (couponCountQueryProgram bound width).run input = (input.bundleMultiplicities width).expanded :=
  rfl

end SymPlGH.TwoSorted
