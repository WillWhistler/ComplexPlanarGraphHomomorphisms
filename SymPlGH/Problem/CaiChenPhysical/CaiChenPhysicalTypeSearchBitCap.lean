module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCappedSearch
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheBounds
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackBounds

/-!
# An explicit bit cap for physical type-discovery states

The stack and faithful cache have checked size bounds depending on
the fixed domain and physical variable count. A duplicate-free last
row has fixed-domain size. Product encoding then gives one explicit
cap for the complete state, including the copied public context and
supplied Mal'tsev frame. This is the cap to generate from the
encoded input before running the capped search fold.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- The checked upper bound for the encoded physical search stack. -/
def physicalTypeSearchStackBitBudget
    (d n : ℕ) : ℕ :=
  2 * ((n + 1) *
    (5 +
      2 * (2 * (n *
        (finBitEncodingUniformBound d + 1) + 1)) +
      2 * (2 * (d *
        (finBitEncodingUniformBound d + 1) + 1)) +
      2 * (d *
        (2 * (d *
          (finBitEncodingUniformBound d + 1) +
            1) + 1) + 1) + 1) + 1)

/-- The checked upper bound for an encoded faithful type cache. -/
def physicalTypeSearchCacheBitBudget
    (d n : ℕ) : ℕ :=
  2 * ((n + 1) *
    (2 * (d *
      (2 * (d *
        (finBitEncodingUniformBound d + 1) +
          1) + 1) + 1) + 1) + 1)

/-- The fixed-domain upper bound for one duplicate-free type row. -/
def physicalTypeSearchRowBitBudget
    (d : ℕ) : ℕ :=
  2 * (d *
    (finBitEncodingUniformBound d + 1) + 1)

/-- Direct encoding of the supplied source markers and Mal'tsev
frame rows, retained in every physical search state. -/
abbrev physicalTypeSearchSourceEncoding
    (d : ℕ) :
    BitEncoding
      (List Unit × List (List (Fin d))) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))

/-- Uniform state-size cap, expressed from the literal context and
source-frame encoding sizes plus the checked stack/cache envelopes. -/
noncomputable def physicalTypeSearchBitCap
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ)
    (context : Context)
    (source : List Unit ×
      List (List (Fin d))) : ℕ :=
  6 +
  4 * contextEncoding.size context +
  2 * (physicalTypeSearchSourceEncoding
    d).size source +
  4 * physicalTypeSearchStackBitBudget
    d n +
  2 * physicalTypeSearchCacheBitBudget
    d n +
  physicalTypeSearchRowBitBudget d

/-- A faithful cache, bounded stack, and duplicate-free last row
fit the explicit cap. No semantic assumptions on the supplied
context or frame rows are hidden in this size inequality. -/
theorem physicalTypeSearchFullState_size_le_cap
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (context : Context)
    (source : List Unit ×
      List (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    (physicalTypeSearchFullStateEncoding
      contextEncoding d).size
        ((context, source),
          ((stack, cache), lastRow)) ≤
      physicalTypeSearchBitCap
        contextEncoding d n context source := by
  have hs :
      (physicalTypeStackEncoding d).size stack ≤
        physicalTypeSearchStackBitBudget
          d n :=
    boundedPhysicalTypeStack_size_le
      d n stack hstack
  have hc :
      (listBitEncoding
        (listBitEncoding
          (listBitEncoding
            (finBitEncoding d)))).size
          cache ≤
        physicalTypeSearchCacheBitBudget
          d n :=
    faithfulPhysicalTypeCache_size_le
      support label hpartition cache
        hcache
  have hr :
      (listBitEncoding
        (finBitEncoding d)).size
          lastRow ≤
        physicalTypeSearchRowBitBudget d :=
    physicalTypeRow_size_le d lastRow
      hlast
  have hsizeEq :
      (physicalTypeSearchFullStateEncoding
        contextEncoding d).size
          ((context, source),
            ((stack, cache), lastRow)) =
        6 +
        4 * contextEncoding.size context +
        2 * (physicalTypeSearchSourceEncoding
          d).size source +
        4 * (physicalTypeStackEncoding d).size
          stack +
        2 * (listBitEncoding
          (listBitEncoding
            (listBitEncoding
              (finBitEncoding d)))).size
            cache +
        (listBitEncoding
          (finBitEncoding d)).size
            lastRow := by
    change
      (prodBitEncoding
        (prodBitEncoding contextEncoding
          (physicalTypeSearchSourceEncoding
            d))
        (prodBitEncoding
          (prodBitEncoding
            (physicalTypeStackEncoding d)
            (listBitEncoding
              (listBitEncoding
                (listBitEncoding
                  (finBitEncoding d)))))
          (listBitEncoding
            (finBitEncoding d)))).size
        ((context, source),
          ((stack, cache), lastRow)) = _
    simp only [prodBitEncoding_size]
    omega
  rw [hsizeEq]
  unfold physicalTypeSearchBitCap
  omega

end SymPlGH.Problem.CaiChen
