module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionStepProgram

/-!
# Class-preserving physical prefix extension

An exact class present at a proper prefix supplies a supported full
extension. The source-frame selector prints such an extension, and
the child selector chooses a colour whose child type still contains
the class. All queries use the supplied costed label oracle and
physical type cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured


/-- One physical step extends a proper prefix and retains its exact
class. The only class test is the supplied costed label oracle through
the completed physical type cache. -/
theorem classExtensionStepProgram_exact
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpreserves : PreservesRelation operation
      (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hroot :
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (arity context)⟩ =
        levelTypes (support context)
          (label context) 0)
    (classId : Fin d) (pre : List (Fin d))
    (hproper : pre.length < arity context)
    (hclass : classId ∈ prefixType
      (support context) (label context) pre) :
    ∃ colour : Fin d,
      (classExtensionStepProgram contextEncoding d
        default operation arity support label
          oracle).run
            (((((context, (markers, rows)), cache),
              classId), pre)) =
        pre ++ [colour] ∧
      classId ∈ prefixType
        (support context) (label context)
          (pre ++ [colour]) := by
  obtain ⟨witness, hwitness, hwitnessPre, _⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      pre classId).1 hclass
  obtain ⟨row, hrow⟩ :=
    prefixExtensionProgram_complete
      default operation hmalTsev
      (support context) hpreserves markers
      hlen rows hrows hframe pre witness
      hwitness hwitnessPre
  obtain ⟨hrowLength, hrowSupport,
      hrowPre⟩ :=
    prefixExtensionProgram_sound
      default operation hmalTsev
      (support context) hpreserves markers
      hlen rows hrows hframe pre witness
      hwitnessPre row hrow
  let target : Fin (arity context) → Fin d :=
    malTsevRowTuple default (arity context) row
  have hprinted : List.ofFn target = row :=
    malTsevRowTuple_ofFn default row hrowLength
  let index : Fin (arity context) :=
    ⟨pre.length, hproper⟩
  have htargetPre :
      (List.ofFn target).take index.val =
        pre := by
    simpa only [hprinted] using hrowPre
  have hclass' : classId ∈ prefixType
      (support context) (label context)
        ((List.ofFn target).take index.val) := by
    rw [htargetPre]
    exact hclass
  obtain ⟨colour, hchild, _, hchildClass⟩ :=
    classExtensionNextChildProgram_exact
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe cache hcache
      hclosed hroot target index classId
      hclass'
  have hchild0 :
      (classExtensionNextChildProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((((context, (markers, rows)),
              (List.ofFn target, pre)), cache),
                classId)) = some colour := by
    simpa only [htargetPre] using hchild
  have hchild' :
      (classExtensionNextChildProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((((context, (markers, rows)),
              (row, pre)), cache), classId)) =
            some colour := by
    simpa only [hprinted] using hchild0
  refine ⟨colour, ?_, ?_⟩
  · rw [classExtensionStepProgram_run, hrow]
    simp only [Option.getD_some, hchild']
  · simpa only [htargetPre] using hchildClass

end SymPlGH.Problem.CaiChen
