module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSwapFreshCache

/-!
# Extracting the complete physical type cache

The generic type search only needs a numeric class-label oracle
and a frame of the support relation. Its exact cache is available
for any encoded context that supplies these resources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ}
variable (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (arity : Context → ℕ)
variable (support : (context : Context) → (Fin (arity context) → Fin d) → Prop)
variable (label : (context : Context) → (Fin (arity context) → Fin d) → Fin d)
variable (oracle : CostedClassLabelOracle Context contextBits d arity support label)
variable (reset : PhysicalTypeSearchFullState Context d)

local notation "Word" => listBitEncoding (finBitEncoding d)
local notation "Cache" => listBitEncoding (listBitEncoding Word)
local notation "Source" => prodBitEncoding contextBits (physicalTypeSearchSourceEncoding d)

/-- Return only the exact physical cache from the generic type
search, using the supplied support-frame rows and arity markers. -/
def physicalTypeCacheProgram :
    Program (Context × (List Unit × List (List (Fin d)))) (List (List (List (Fin d)))) Source Cache := by
  let fullBits := physicalTypeSearchFullStateEncoding contextBits d
  let stateBits := physicalTypeSearchStateEncoding d
  let stackBits := physicalTypeStackEncoding d
  let search := (physicalTypeBudgetedSearchProgram contextBits d fallback operation
    arity support label oracle reset).comp (physicalTypeInitialStateProgram contextBits d)
  let full := (projectSecond unaryNatBitEncoding fullBits).comp search
  let mutable := (projectSecond Source stateBits).comp full
  let stackCache := (projectFirst (prodBitEncoding stackBits Cache) Word).comp mutable
  exact (projectSecond stackBits Cache).comp stackCache

/-- The type cache program computes the type cache. -/
@[simp] theorem physicalTypeCacheProgram_run (context : Context)
    (markers : List Unit) (rows : List (List (Fin d))) :
    (physicalTypeCacheProgram contextBits fallback operation arity support label oracle reset).run
      (context, (markers, rows)) =
    ((physicalTypeBudgetedSearchProgram contextBits d fallback operation arity support label oracle reset).run
      ((physicalTypeInitialStateProgram contextBits d).run (context, (markers, rows)))).2.2.1.2 :=
  rfl

/-- On a valid support frame, the physical cache contains exactly
the attainable class sets at every prefix length. -/
theorem physicalTypeCacheProgram_correct
    (malTsev : IsMalTsev operation) (context : Context)
    (preserves : PreservesRelation operation (support context))
    (partition : IsPrefixTypePartition (support context) (label context))
    (markers : List Unit) (markerCount : markers.length = arity context)
    (rows : List (List (Fin d))) (rowLengths : ∀ row ∈ rows, row.length = arity context)
    (frame : MalTsevFrame (support context) (fun tuple => List.ofFn tuple ∈ rows)) :
    let cache := (physicalTypeCacheProgram contextBits fallback operation arity support label oracle reset).run
      (context, (markers, rows))
    IsFaithfulPhysicalTypeCache (support context) (label context) cache ∧
      (∀ level : Fin (arity context + 1),
        physicalKnownTypes cache level = levelTypes (support context) (label context) level.val) := by
  simp only [physicalTypeCacheProgram_run]
  exact ⟨physicalTypeBudgetedSearchProgram_initial_cache_faithful contextBits d fallback operation
      malTsev arity support label oracle reset context preserves partition
      markers markerCount rows rowLengths frame,
    physicalTypeBudgetedSearchProgram_initial_cache_complete contextBits d fallback operation
      malTsev arity support label oracle reset context preserves partition
      markers markerCount rows rowLengths frame⟩

end SymPlGH.Problem.CaiChen
