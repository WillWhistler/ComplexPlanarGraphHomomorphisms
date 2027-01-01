module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionFoldClient

/-!
# Correctness of the marker-threaded class extension

One marker is consumed for each unprinted coordinate. The physical
step retains the exact class at every prefix. At full length, exact
prefix-type membership identifies a supported complete row with the
specified class label.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

attribute [local irreducible]
  classExtensionFoldClient classExtensionStepProgram
  classExtensionFoldProgram

private theorem stateAfter_exactClass
    {RetainedValue Element : Type}
    (step : ((RetainedValue × List Element) × Unit) →
      (RetainedValue × List Element))
    (retained : RetainedValue)
    (n : ℕ) (classTest : List Element → Prop)
    (hstep : ∀ pre,
      pre.length < n → classTest pre →
      ∃ colour : Element,
        step ((retained, pre), ()) =
          (retained, pre ++ [colour]) ∧
        classTest (pre ++ [colour]))
    (fuel : List Unit) :
    ∀ pre : List Element,
      pre.length + fuel.length = n →
      classTest pre →
      ∃ row : List Element,
        stateAfter step (retained, pre) fuel =
          (retained, row) ∧
        row.length = n ∧ classTest row := by
  induction fuel with
  | nil =>
      intro pre hlength hclass
      refine ⟨pre, ?_, ?_, hclass⟩
      · rfl
      · simpa only [List.length_nil, Nat.add_zero]
          using hlength
  | cons marker remaining ih =>
      intro pre hlength hclass
      have hproper : pre.length < n := by
        cases marker
        simp only [List.length_cons] at hlength
        omega
      obtain ⟨colour, hnext, hchild⟩ :=
        hstep pre hproper hclass
      have htailLength :
          (pre ++ [colour]).length +
            remaining.length = n := by
        simp only [List.length_append,
          List.length_cons, List.length_nil]
          at hlength ⊢
        omega
      obtain ⟨row, hrun, hrowLength,
        hrowClass⟩ :=
        ih (pre ++ [colour]) htailLength
          hchild
      refine ⟨row, ?_, hrowLength, hrowClass⟩
      cases marker
      rw [show stateAfter step (retained, pre)
        (() :: remaining) =
          stateAfter step
            (step ((retained, pre), ()))
              remaining by rfl,
        hnext]
      exact hrun

/-- The costed physical fold prints a supported full row carrying
the requested class when given exactly one marker per absent
coordinate. The label query and completed cache are explicit. -/
theorem classExtensionFoldProgram_exact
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
    (fuel : List Unit)
    (hfuel : pre.length + fuel.length =
      arity context)
    (hclass : classId ∈ prefixType
      (support context) (label context) pre) :
    ∃ row : List (Fin d),
      (classExtensionFoldProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((((((context, (markers, rows)), cache),
              classId), pre), fuel)) =
        (((((context, (markers, rows)), cache),
          classId), row)) ∧
      row.length = arity context ∧
      (∃ tuple : Fin (arity context) → Fin d,
        support context tuple ∧
        label context tuple = classId ∧
        List.ofFn tuple = row) := by
  let retained :=
    (((context, (markers, rows)), cache), classId)
  let step :=
    (classExtensionFoldClient contextEncoding d
      default operation arity support label
        oracle).run
  let classTest := fun word : List (Fin d) =>
    classId ∈ prefixType
      (support context) (label context) word
  have hstep : ∀ word,
      word.length < arity context →
      classTest word →
      ∃ colour : Fin d,
        step ((retained, word), ()) =
          (retained, word ++ [colour]) ∧
        classTest (word ++ [colour]) := by
    intro word hproper hprefixClass
    obtain ⟨colour, hrun, hchildClass⟩ :=
      classExtensionStepProgram_exact
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe cache hcache
        hclosed hroot classId word hproper
        hprefixClass
    refine ⟨colour, ?_, hchildClass⟩
    dsimp only [step, retained]
    rw [classExtensionFoldClient_run, hrun]
  obtain ⟨row, hrun, hrowLength,
    hrowClass⟩ :=
    stateAfter_exactClass step retained
      (arity context) classTest hstep
      fuel pre hfuel hclass
  obtain ⟨tuple, hsupported, htuplePre,
    hlabel⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      row classId).1 hrowClass
  refine ⟨row, ?_, hrowLength,
    ⟨tuple, hsupported, hlabel, ?_⟩⟩
  · rw [classExtensionFoldProgram_run]
    exact hrun
  · have htake :
        (List.ofFn tuple).take
          (arity context) = List.ofFn tuple :=
      List.take_of_length_le (by simp)
    rw [hrowLength, htake] at htuplePre
    exact htuplePre

end SymPlGH.Problem.CaiChen
