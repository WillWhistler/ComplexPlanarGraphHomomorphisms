module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassSweepSemantic
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Direct word bound for a fixed-domain physical class-entry family

The tagged sweep prints one entry per numeric class. Each entry has a
fixed-domain name, a `d`-coordinate field vector, `n` unit markers,
and a bounded frame of `n`-coordinate finite-domain rows. The bound
below uses these literal shapes rather than an output-size witness
for the class-sweep program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- Encoded allowance for one physical class entry at active prefix
arity `n`, when every field coordinate has at most `fieldBits` bits. -/
def physicalClassEntryBitBudget
    (d n fieldBits : ℕ) : ℕ :=
  let finBits := finBitEncodingUniformBound d
  let frameRows := n * d + n * d * d
  2 * finBits +
    4 * (d * (fieldBits + 1) + 1) +
    4 * (n + 1) +
    2 * (frameRows *
      (2 * (n * (finBits + 1) + 1) + 1) + 1) + 3

/-- The whole `d`-entry list has one more framing level. -/
def physicalClassEntryFamilyBitBudget
    (d n fieldBits : ℕ) : ℕ :=
  2 * (d *
    (physicalClassEntryBitBudget d n fieldBits + 1) + 1)

/-- A physically shaped class entry fits its direct encoding budget.
The field-coordinate premise is stated on the stored vector, so this
theorem does not infer numeric size from projective-ray completeness. -/
theorem physicalClassEntry_size_le
    {d : ℕ} (P : Presentation d)
    (n fieldBits : ℕ)
    (entry : SplitLocalClassEntry P)
    (hvectorLength : entry.2.1.length = d)
    (hfield : ∀ value ∈ entry.2.1,
      P.bitEncoding.size value ≤ fieldBits)
    (hmarkers : entry.2.2.1.length = n)
    (hrowsLength : entry.2.2.2.length ≤
      n * d + n * d * d)
    (hrow : ∀ row ∈ entry.2.2.2,
      row.length = n) :
    (splitLocalClassEntryEncoding P).size entry ≤
      physicalClassEntryBitBudget d n fieldBits := by
  let finBits := finBitEncodingUniformBound d
  let rowBits := 2 * (n * (finBits + 1) + 1)
  let frameRows := n * d + n * d * d
  have hfin : (finBitEncoding d).size entry.1 ≤
      finBits :=
    finBitEncoding_size_le_uniformBound d entry.1
  have hvector :
      (listBitEncoding P.bitEncoding).size entry.2.1 ≤
        2 * (d * (fieldBits + 1) + 1) := by
    have h := listBitEncoding_size_le P.bitEncoding
      entry.2.1 fieldBits hfield
    simpa only [hvectorLength] using h
  have hmarker :
      (listBitEncoding unitBitEncoding).size
        entry.2.2.1 ≤ 2 * (n + 1) := by
    have h := listBitEncoding_size_le unitBitEncoding
      entry.2.2.1 0 (by
        intro value _
        simp)
    simpa [hmarkers] using h
  have hrowBits : ∀ row ∈ entry.2.2.2,
      (listBitEncoding (finBitEncoding d)).size row ≤
        rowBits := by
    intro row hmem
    have h := finListBitEncoding_size_le_uniformBound
      d row
    simpa only [hrow row hmem, rowBits, finBits]
      using h
  have hframe :
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))).size
          entry.2.2.2 ≤
        2 * (frameRows * (rowBits + 1) + 1) := by
    have h := listBitEncoding_size_le
      (listBitEncoding (finBitEncoding d))
      entry.2.2.2 rowBits hrowBits
    exact h.trans (by
      simp only [frameRows]
      gcongr)
  simp only [splitLocalClassEntryEncoding,
    splitLocalClassStateEncoding, prodBitEncoding_size]
  unfold physicalClassEntryBitBudget
  dsimp only
  simp only [finBits, rowBits, frameRows] at hfin hframe
  omega

/-- Exactly `d` physically shaped class entries have a direct
source-coordinate word cap, independent of the class-sweep program's
generic output-size polynomial. -/
theorem physicalClassEntryFamily_size_le
    {d : ℕ} (P : Presentation d)
    (n fieldBits : ℕ)
    (entries : List (SplitLocalClassEntry P))
    (hlength : entries.length = d)
    (hshape : ∀ entry ∈ entries,
      entry.2.1.length = d ∧
      (∀ value ∈ entry.2.1,
        P.bitEncoding.size value ≤ fieldBits) ∧
      entry.2.2.1.length = n ∧
      (∀ row ∈ entry.2.2.2,
        row.length = n) ∧
      entry.2.2.2.length ≤
        n * d + n * d * d) :
    (listBitEncoding
      (splitLocalClassEntryEncoding P)).size entries ≤
      physicalClassEntryFamilyBitBudget d n fieldBits := by
  have hentry : ∀ entry ∈ entries,
      (splitLocalClassEntryEncoding P).size entry ≤
        physicalClassEntryBitBudget d n fieldBits := by
    intro entry hmem
    obtain ⟨hv, hb, hm, hr, hc⟩ := hshape entry hmem
    exact physicalClassEntry_size_le P n fieldBits
      entry hv hb hm hc hr
  have hlist := listBitEncoding_size_le
    (splitLocalClassEntryEncoding P) entries
    (physicalClassEntryBitBudget d n fieldBits) hentry
  simpa [physicalClassEntryFamilyBitBudget, hlength]
    using hlist

/-- A stored class vector reads one physical ray-table row, or the
zero default when its numeric name is absent. Every one of its field
words is bounded by the encoded table plus the fixed zero word. -/
theorem physicalRayVector_fieldSize_le_tableWord
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source : OriginalRaySource P L)
    (classId : Fin d) (value : P.K)
    (hvalue : value ∈
      List.ofFn (physicalRayVector P source.val.2
        classId)) :
    P.bitEncoding.size value ≤
      P.bitEncoding.size 0 +
        (listBitEncoding
          (listBitEncoding P.bitEncoding)).size
            source.val.2 := by
  rw [physicalRayVector_ofFn_source P L source
    classId] at hvalue
  by_cases hindex : classId.val < source.val.2.length
  · rw [List.getD_eq_getElem source.val.2
      (List.replicate d 0) hindex] at hvalue
    have hrow : source.val.2[classId.val] ∈
        source.val.2 := List.getElem_mem hindex
    have hcoord := elementSize_le_listBitEncodingSize
      P.bitEncoding hvalue
    have htable := elementSize_le_listBitEncodingSize
      (listBitEncoding P.bitEncoding) hrow
    omega
  · rw [List.getD_eq_default source.val.2
      (List.replicate d 0)
      (Nat.le_of_not_gt hindex)] at hvalue
    have hzero : value = 0 := by
      exact (List.mem_replicate.mp hvalue).2
    subst value
    omega

end SymPlGH.Problem.CaiChen
