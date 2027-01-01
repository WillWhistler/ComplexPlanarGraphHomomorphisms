module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayLocalPacket
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketCanonicalSelector

/-!
# Exact selectors from the support witness of one marginal

The fixed-domain class sweep prints each representative together
with a common-prefix witness frame. The generic packet selector
then reads the requested normalized row by class membership,
without repeating the numerical marginal evaluation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
variable (arity : Context → ℕ) (f : (context : Context) → (Fin (arity context + 1) → Fin d) → P.K)
variable (exactRow : ∀ context tuple, nonplanarRowVector (f context) tuple ≠ 0 →
  writer.run (context, List.ofFn tuple) = List.ofFn (nonplanarRowVector (f context) tuple))
variable (reset : PhysicalTypeSearchFullState (EntryRayCertifiedTable P arity f) d)
variable (movedReset : PhysicalTypeSearchFullState (NumericSwapSequenceContext (EntryRayCertifiedTable P arity f)) d)

local notation "Table" => EntryRayCertifiedTable P arity f
local notation "TableBits" => BitEncoding.restrict (rayClassTableContextEncoding P contextBits)
  (IsCompleteRayClassTable P arity
    (fun context tuple => nonplanarRowVector (f context) tuple ≠ 0)
    (fun context tuple => nonplanarRowVector (f context) tuple))
local notation "Ambient" => physicalTypeSearchSourceEncoding d
local notation "Retained" => prodBitEncoding TableBits Ambient
local notation "Names" => finBitEncoding d
local notation "Starts" => prodBitEncoding Retained Names
local notation "Coefficients" => listBitEncoding P.bitEncoding
local notation "Tag" => splitLocalClassEntryEncoding P

def entryRayClassEntryProgram :
    Program ((EntryRayCertifiedTable P arity f × (List Unit × List (List (Fin d)))) × Fin d)
      (Fin d × (List P.K × (List Unit × List (List (Fin d))))) Starts Tag := by
  let retained := projectFirst Retained Names
  let classId := projectSecond Retained Names
  let table := (projectFirst TableBits Ambient).comp retained
  let raw : Program Table (List (List P.K)) TableBits (listBitEncoding Coefficients) :=
    (projectSecond contextBits (listBitEncoding Coefficients)).restrictInput
  let index := (ofFiniteDomain Names natBitEncoding Fin.val).comp classId
  let coefficients := (selectFramedListGetD Coefficients (List.replicate d 0)).comp
    (index.fanout (raw.comp table))
  let markers := (projectFirst (listBitEncoding unitBitEncoding)
    (listBitEncoding (listBitEncoding Names))).comp ((projectSecond TableBits Ambient).comp retained)
  let witnesses := entryRayClassFrameProgram P contextBits fallback operation writer arity f exactRow reset movedReset
  exact classId.fanout (coefficients.fanout (markers.fanout witnesses))

/-- Print the class ID, slot coefficients, and exact witness frame
for every numeric class name. -/
def entryRayClassEntriesProgram :
    Program (EntryRayCertifiedTable P arity f × (List Unit × List (List (Fin d))))
      (List (SplitLocalClassEntry P)) Retained (listBitEncoding Tag) :=
  (retainedWordRow (entryRayClassEntryProgram P contextBits fallback operation writer arity f exactRow reset movedReset)).comp
    ((Program.identity Retained).fanout (constant Retained (listBitEncoding Names) (List.finRange d)))

private theorem entryRayClassEntriesProgram_run (table : EntryRayCertifiedTable P arity f)
    (markers : List Unit) (ambient : List (List (Fin d))) :
    (entryRayClassEntriesProgram P contextBits fallback operation writer arity f exactRow reset movedReset).run
        (table, (markers, ambient)) =
      (List.finRange d).map (fun j => (j, (table.val.2.getD j.val (List.replicate d 0),
        (markers, (entryRayClassFrameProgram P contextBits fallback operation writer arity f exactRow reset movedReset).run
          ((table, (markers, ambient)), j))))) := by
  simp only [entryRayClassEntriesProgram, entryRayClassEntryProgram, Program.comp_run,
    retainedWordRow_run, Program.fanout_run, Program.identity_run, constant_run,
    projectFirst_run, projectSecond_run, ofFiniteDomain_run, selectFramedListGetD_run]
  rfl

/-- The sweep emits one entry per domain value and each class
frame contains only linearly many rows in the prefix arity. -/
theorem entryRayClassEntriesProgram_shape (table : EntryRayCertifiedTable P arity f)
    (markers : List Unit) (ambient : List (List (Fin d))) :
    let entries := (entryRayClassEntriesProgram P contextBits fallback operation writer arity f exactRow reset movedReset).run
      (table, (markers, ambient))
    entries.length = d ∧
      ∀ item ∈ entries, item.2.2.2.length ≤ markers.length * d + markers.length * d * d := by
  simp only [entryRayClassEntriesProgram_run, List.length_map, List.length_finRange]
  refine ⟨True.intro, ?_⟩
  intro item present
  obtain ⟨classId, _, rfl⟩ := List.mem_map.mp present
  unfold entryRayClassFrameProgram
  rw [physicalClassFrameFromSupportProgram_run]
  apply classFrameSourceProgram_length_le

section Exact

variable (table : EntryRayCertifiedTable P arity f)
variable (malTsev : IsMalTsev operation) (positive : 0 < arity table.val.1)
variable (preserves : PreservesRelation operation
  (fun tuple => nonplanarRowVector (f table.val.1) tuple ≠ 0))
variable (preservesPairs : PreservesRelation operation (NonplanarNonzeroRowRayRelation P (f table.val.1)))
variable (markers : List Unit) (markerCount : markers.length = arity table.val.1)
variable (ambient : List (List (Fin d))) (rowLengths : ∀ row ∈ ambient, row.length = arity table.val.1)
variable (frame : MalTsevFrame (fun tuple => nonplanarRowVector (f table.val.1) tuple ≠ 0)
  (fun tuple => List.ofFn tuple ∈ ambient))

include malTsev positive preserves preservesPairs markerCount rowLengths frame in
/-- The printed entries meet the exact local class-selector contract
on the active marginal. -/
theorem entryRayClassEntriesProgram_correct :
    IsPhysicalHigherClassEntryFamily P (f table.val.1)
      (entryRayLocalHigherPacket P contextBits fallback writer arity f table (exactRow table.val.1))
      operation
      ((entryRayClassEntriesProgram P contextBits fallback operation writer arity f exactRow reset movedReset).run
        (table, (markers, ambient))) := by
  let packet := entryRayLocalHigherPacket P contextBits fallback writer arity f table (exactRow table.val.1)
  have fibreEq (j : Fin d) : (fun pre => packet.label pre = some j) =
      LabelledClassFiber (fun tuple => nonplanarRowVector (f table.val.1) tuple ≠ 0)
        (suppliedRayClassLabel P contextBits writer fallback table) j := by
    funext pre
    exact propext (entryRayLocalHigherPacket_label_iff P contextBits fallback writer arity f table
      (exactRow table.val.1) pre j)
  rw [entryRayClassEntriesProgram_run]
  refine ⟨?_, ?_, ?_⟩
  · intro item member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    have exact := entryRayClassFrameProgram_correct P contextBits fallback operation writer arity f exactRow
      reset movedReset malTsev table positive preserves preservesPairs markers markerCount ambient rowLengths frame j
    have vector := (physicalRayVector_ofFn_certifiedEntryTable P arity f table j).symm
    have fibre := entryRayLocalHigherPacket_fiber_preserved P contextBits fallback operation writer arity f table
      (exactRow table.val.1) malTsev preservesPairs j
    exact ⟨vector, markerCount, exact.1, fibre, by rw [fibreEq j]; exact exact.2⟩
  · intro pre j _
    exact ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
  · exact entryRayLocalHigherPacket_vector_ne_zero P contextBits fallback writer arity f table (exactRow table.val.1)

end Exact

end SymPlGH.Problem.CaiChen
