module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheOutput
public import SymPlGH.Problem.CaiChenClass.CaiChenClassFrameSourceSemantic

/-!
# A class frame from an exact label oracle and an ambient witness

The type cache is computed from the ambient support frame. The
class splitter then finds a common-prefix frame for one
selected class, including the earlier-coordinate equality witnesses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ} (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (arity : Context → ℕ)
variable (support : (context : Context) → (Fin (arity context) → Fin d) → Prop)
variable (label : (context : Context) → (Fin (arity context) → Fin d) → Fin d)
variable (oracle : CostedClassLabelOracle Context contextBits d arity support label)
variable (reset : PhysicalTypeSearchFullState Context d)
variable (movedReset : PhysicalTypeSearchFullState (NumericSwapSequenceContext Context) d)

local notation "Ambient" => physicalTypeSearchSourceEncoding d
local notation "Source" => prodBitEncoding contextBits Ambient
local notation "Names" => finBitEncoding d
local notation "Word" => listBitEncoding Names
local notation "Rows" => listBitEncoding Word
local notation "Cache" => listBitEncoding Rows

/-- Produce a frame for the requested class, starting with just the
original-order support frame and costed label oracle. -/
def physicalClassFrameFromSupportProgram :
    Program ((Context × (List Unit × List (List (Fin d)))) × Fin d)
      (List (List (Fin d))) (prodBitEncoding Source Names) Rows := by
  let src := projectFirst Source Names
  let context := (projectFirst contextBits Ambient).comp src
  let ambient := (projectSecond contextBits Ambient).comp src
  let cache := (physicalTypeCacheProgram contextBits fallback operation arity support label
    oracle reset).comp src
  let prepared := context.fanout (ambient.fanout cache)
  let classId := projectSecond Source Names
  exact (classFrameSourceProgram contextBits d fallback operation arity support label oracle movedReset).comp
    (prepared.fanout classId)

/-- The class frame program computes the class frame from the support. -/
@[simp] theorem physicalClassFrameFromSupportProgram_run
    (context : Context) (markers : List Unit) (rows : List (List (Fin d))) (classId : Fin d) :
    (physicalClassFrameFromSupportProgram contextBits fallback operation arity support label oracle
      reset movedReset).run ((context, (markers, rows)), classId) =
    (classFrameSourceProgram contextBits d fallback operation arity support label oracle movedReset).run
      ((context, ((markers, rows),
        (physicalTypeCacheProgram contextBits fallback operation arity support label oracle reset).run
          (context, (markers, rows)))), classId) := rfl

/-- Exact source-paid frame of one numeric class. The companion
partition assumptions concern the same labels in the coordinates
needed to retrieve each class fibre's witness rows. -/
theorem physicalClassFrameFromSupportProgram_correct
    (malTsev : IsMalTsev operation)
    (context : Context) (positive : 0 < arity context)
    (preserves : PreservesRelation operation (support context))
    (partition : IsPrefixTypePartition (support context) (label context))
    (movedPartition : ∀ chosen : Fin (arity context),
      IsPrefixTypePartition
        (AdjacentSwapRelationSequence (support context)
          (selectedSwapWordPositionsPositive positive chosen))
        (fun tuple => label context (inverseTypedSwapSequence
          (selectedSwapWordPositionsPositive positive chosen) tuple)))
    (markers : List Unit) (markerCount : markers.length = arity context)
    (rows : List (List (Fin d))) (rowLengths : ∀ row ∈ rows, row.length = arity context)
    (frame : MalTsevFrame (support context) (fun tuple => List.ofFn tuple ∈ rows))
    (classId : Fin d)
    (classPreserves : PreservesRelation operation (LabelledClassFiber (support context) (label context) classId)) :
    let witnesses := (physicalClassFrameFromSupportProgram contextBits fallback operation arity support label
      oracle reset movedReset).run ((context, (markers, rows)), classId)
    (∀ row ∈ witnesses, row.length = arity context) ∧
      MalTsevFrame (LabelledClassFiber (support context) (label context) classId)
        (fun tuple => List.ofFn tuple ∈ witnesses) := by
  let cache := (physicalTypeCacheProgram contextBits fallback operation arity support label oracle reset).run
    (context, (markers, rows))
  obtain ⟨faithful, levels⟩ := physicalTypeCacheProgram_correct contextBits fallback operation arity
    support label oracle reset malTsev context preserves partition markers markerCount rows rowLengths frame
  have closed : IsSuccessorClosedTypeList (support context) (label context) (physicalKnownTypes cache) := by
    intro level parent _ child childIn _
    rw [levels level.succ]
    exact childIn
  have atRoot := levels ⟨0, Nat.zero_lt_succ (arity context)⟩
  obtain ⟨sound, _, classFrame⟩ := classFrameSourceProgram_sound_pair_frame contextBits d fallback
    operation malTsev arity support label oracle movedReset context positive preserves partition
    markers markerCount rows rowLengths frame cache faithful closed atRoot classId classPreserves movedPartition
  simp only [physicalClassFrameFromSupportProgram_run]
  refine ⟨?_, classFrame⟩
  intro row member
  obtain ⟨tuple, printed, _⟩ := sound row member
  rw [← printed, List.length_ofFn]

end SymPlGH.Problem.CaiChen
