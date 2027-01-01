module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassRepresentativeRowProgram

/-!
# First-coordinate witnesses and the unary class frame

The source-paid class representative row retains the observed first
colour. For unary relations, this one-coordinate coverage is a complete
frame of the selected labelled class. The class-label oracle, physical
cache, source frame, Mal'tsev operation and Type Partition remain
explicit hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Every member of a selected class has a physically printed complete
representative with the same first coordinate. -/
theorem classRepresentativeRowProgram_firstWitness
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
    (hpositive : 0 < arity context)
    (hpreserves : PreservesRelation operation
      (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ (arity context)⟩ =
        levelTypes (support context) (label context) 0)
    (classId : Fin d)
    (target : Fin (arity context) → Fin d)
    (htarget : LabelledClassFiber
      (support context) (label context) classId target) :
    ∃ representative : Fin (arity context) → Fin d,
      List.ofFn representative ∈
        (classRepresentativeRowProgram contextEncoding d
          default operation arity support label oracle).run
            ((context, ((markers, rows), cache)), classId) ∧
      LabelledClassFiber (support context)
        (label context) classId representative ∧
      representative ⟨0, hpositive⟩ =
        target ⟨0, hpositive⟩ := by
  let first := target ⟨0, hpositive⟩
  have hcolour : first ∈
      (firstClassObservedProgram contextEncoding d
        default operation arity support label oracle).run
          ((context, ((markers, rows), cache)), classId) :=
    (firstClassObservedProgram_exact contextEncoding d default
      operation hmalTsev arity support label oracle context
      hpositive hpreserves hpartition markers hlen rows hrows
      hframe cache hcache hclosed hroot classId first).2
        ⟨target, htarget, rfl⟩
  obtain ⟨row, hrow, hhead⟩ :=
    (classRepresentativeRowProgram_firstColour_iff
      contextEncoding d default operation hmalTsev arity
      support label oracle context hpositive hpreserves
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId first).1 hcolour
  obtain ⟨_, representative, hsupport, hlabel, hrepr⟩ :=
    classRepresentativeRowProgram_exact
      contextEncoding d default operation hmalTsev arity
      support label oracle context hpositive hpreserves
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId row hrow
  refine ⟨representative, ?_, ⟨hsupport, hlabel⟩, ?_⟩
  · rw [hrepr]
    exact hrow
  · have hheadRep : (List.ofFn representative).head? =
        some first := by
      rw [hrepr]
      exact hhead
    have hex : ∃ h : 0 < arity context,
        representative ⟨0, h⟩ = first := by
      simpa [List.head?_eq_getElem?] using hheadRep
    obtain ⟨_, hvalue⟩ := hex
    exact hvalue

end SymPlGH.Problem.CaiChen
