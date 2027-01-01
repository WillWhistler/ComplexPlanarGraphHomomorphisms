module

public import SymPlGH.Problem.CaiChen.CaiChenUniformPacketRecord
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Uniform indexed packet lookup in completed records

The index and the entire stack are encoded runtime input. A missing
record yields an empty class-entry list, whose normalized packet is
absent. A present record supplies its previously printed class
entries without running a scalar-specific class sweep.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A stack of packet records of the original marginal. -/
abbrev OriginalMarginalPacketStack
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  List (OriginalMarginalPacketRecord P L)

/-- The bit encoding of `OriginalMarginalPacketStack P L`. -/
noncomputable def originalMarginalPacketStackEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalMarginalPacketStack P L) :=
  listBitEncoding (originalMarginalPacketRecordEncoding P L)

/-- A packet stack with an index into it. -/
abbrev StackIndexedPacketRowContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  OriginalMarginalPacketStack P L ×
    (ℕ × List (Fin d))

/-- The bit encoding of `StackIndexedPacketRowContext P L`. -/
noncomputable def stackIndexedPacketRowContextEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (StackIndexedPacketRowContext P L) :=
  prodBitEncoding
    (originalMarginalPacketStackEncoding P L)
    (prodBitEncoding natBitEncoding
      (listBitEncoding (finBitEncoding d)))

/-- Read and normalize one previously printed class packet at a
runtime stack index. No scalar client is used by this program. -/
noncomputable def stackIndexedNormalizedPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (StackIndexedPacketRowContext P L)
      (Option (Fin d × List P.K))
      (stackIndexedPacketRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))) := by
  let R := originalMarginalPacketRecordEncoding P L
  let S := originalMarginalPacketStackEncoding P L
  let Entry := splitLocalClassEntryEncoding P
  let Entries := listBitEncoding Entry
  let AllEntries := listBitEncoding Entries
  let A := listBitEncoding (finBitEncoding d)
  let Query := prodBitEncoding natBitEncoding A
  let In := stackIndexedPacketRowContextEncoding P L
  let stack : Program _ _ In S := projectFirst S Query
  let query : Program _ _ In Query := projectSecond S Query
  let index : Program _ _ In natBitEncoding :=
    (projectFirst natBitEncoding A).comp query
  let pre : Program _ _ In A :=
    (projectSecond natBitEncoding A).comp query
  let classEntries : Program
      (OriginalMarginalPacketRecord P L)
      (List (SplitLocalClassEntry P)) R Entries :=
    projectSecond (originalMarginalPhysicalRecordEncoding P L)
      Entries
  let allEntries : Program _ _ In AllEntries :=
    (mapFramedList classEntries).comp stack
  let selected : Program _ _ In Entries :=
    (selectFramedListGetD Entries []).comp
      (index.fanout allEntries)
  exact (higherClassNormalizedPacketSelectorProgram
    P fallback operation).comp (pre.fanout selected)

/-- The normalised packet program computes the higher class packet at the indexed stack entry. -/
@[simp] theorem stackIndexedNormalizedPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (stack : OriginalMarginalPacketStack P L)
    (index : ℕ) (pre : List (Fin d)) :
    (stackIndexedNormalizedPacketProgram P L fallback
      operation).run (stack, (index, pre)) =
      (higherClassNormalizedPacketSelectorProgram
        P fallback operation).run
          (pre, (stack.map Prod.snd)[index]?.getD []) := by
  rfl

/-- At a present index, normalization uses exactly the stored entry
list at that index. -/
theorem stackIndexedNormalizedPacketProgram_run_of_selected
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (stack : OriginalMarginalPacketStack P L)
    (index : ℕ) (pre : List (Fin d))
    (record : OriginalMarginalPacketRecord P L)
    (hselected : stack[index]? = some record) :
    (stackIndexedNormalizedPacketProgram P L fallback
      operation).run (stack, (index, pre)) =
      (higherClassNormalizedPacketSelectorProgram
        P fallback operation).run (pre, record.2) := by
  rw [stackIndexedNormalizedPacketProgram_run]
  simp [List.getElem?_map, hselected]

end SymPlGH.Problem.CaiChen
