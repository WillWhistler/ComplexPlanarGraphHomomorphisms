module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayFirstIndex
public import SymPlGH.Problem.CaiChen.CaiChenTypeSplitInterface
public import SymPlGH.Problem.CaiChenClass.CaiChenClassPartitionLabelTransfer
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed class labels from supplied exact row representatives

The row evaluator and representative table are explicit resources.
The table certificate says its physical rows are typed, at most `d`
in number, and cover every supported nonzero row ray. It is erased
from the input encoding. The construction turns the source-paid row
evaluator into the numeric label oracle consumed by Cai–Chen's type
split. A separate constructor must produce the certified table.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The physical source for one row-class query. -/
abbrev RayClassTableContext
    {d : ℕ} (P : Presentation d) (Context : Type) :=
  Context × List (List P.K)

/-- The bit encoding of `RayClassTableContext P Context`. -/
noncomputable def rayClassTableContextEncoding
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context) :
    BitEncoding (RayClassTableContext P Context) :=
  prodBitEncoding contextEncoding
    (listBitEncoding (listBitEncoding P.bitEncoding))

/-- Evaluate one exact target row, compare it against each supplied
representative, and return the first matching physical index. -/
noncomputable def suppliedRayClassIndexProgram
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding)) :
    Program
      (RayClassTableContext P Context × List (Fin d)) ℕ
      (prodBitEncoding
        (rayClassTableContextEncoding P contextEncoding)
        (listBitEncoding (finBitEncoding d)))
      natBitEncoding := by
  let Row := listBitEncoding P.bitEncoding
  let Reps := listBitEncoding Row
  let Tuple := listBitEncoding (finBitEncoding d)
  let Table := rayClassTableContextEncoding P contextEncoding
  let Input := prodBitEncoding Table Tuple
  let supplied : Program _ (RayClassTableContext P Context)
      Input Table := projectFirst Table Tuple
  let context : Program _ Context Input contextEncoding :=
    (projectFirst contextEncoding Reps).comp supplied
  let representatives : Program _ (List (List P.K))
      Input Reps :=
    (projectSecond contextEncoding Reps).comp supplied
  let tuple : Program _ (List (Fin d)) Input Tuple :=
    projectSecond Table Tuple
  let target : Program _ (List P.K) Input Row :=
    rowWriter.comp (context.fanout tuple)
  exact (firstNonzeroRowRayIndexProgram P).comp
    (target.fanout representatives)

/-- The class index program returns the class label of a row from the supplied representatives. -/
@[simp] theorem suppliedRayClassIndexProgram_run
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding))
    (context : Context) (representatives : List (List P.K))
    (tuple : List (Fin d)) :
    (suppliedRayClassIndexProgram P contextEncoding rowWriter).run
      ((context, representatives), tuple) =
    (firstNonzeroRowRayIndexProgram P).run
      (rowWriter.run (context, tuple), representatives) := by
  rfl

/-- Semantic validity of a supplied class table. Every encoded row
has exactly `d` field entries, and every supported target meets one
of its nonzero rays. Repeated rays are harmless: the first index is
the canonical numeric name. -/
def IsCompleteRayClassTable
    {d : ℕ} (P : Presentation d)
    {Context : Type} (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (row : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d → P.K)
    (source : RayClassTableContext P Context) : Prop :=
  ∃ representatives : List (Fin d → P.K),
    source.2 = representatives.map List.ofFn ∧
    representatives.length ≤ d ∧
    ∀ tuple, support source.1 tuple →
      ∃ representative ∈ representatives,
        row source.1 tuple ≠ 0 ∧
        representative ≠ 0 ∧
        projectiveRay P.K (row source.1 tuple) =
          projectiveRay P.K representative

/-- The semantic class name is the bounded first matching index.
The default is used only for unsupported or malformed queries. -/
noncomputable def suppliedRayClassLabel
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding))
    (default : Fin d)
    {arity : Context → ℕ}
    {support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop}
    {row : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d → P.K}
    (source : {source : RayClassTableContext P Context //
      IsCompleteRayClassTable P arity support row source})
    (tuple : Fin (arity source.val.1) → Fin d) : Fin d :=
  let index := (suppliedRayClassIndexProgram
    P contextEncoding rowWriter).run
      (source.val, List.ofFn tuple)
  if h : index < d then ⟨index, h⟩ else default

/-- The physical class query restricted to certified tables. -/
noncomputable def suppliedRayClassLabelOracle
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (row : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d → P.K)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding))
    (hrow : ∀ context tuple,
      support context tuple →
        rowWriter.run (context, List.ofFn tuple) =
          List.ofFn (row context tuple))
    (default : Fin d) :
    CostedClassLabelOracle
      {source : RayClassTableContext P Context //
        IsCompleteRayClassTable P arity support row source}
      (BitEncoding.restrict
        (rayClassTableContextEncoding P contextEncoding)
        (IsCompleteRayClassTable P arity support row))
      d (fun source => arity source.val.1)
      (fun source tuple => support source.val.1 tuple)
      (suppliedRayClassLabel P contextEncoding
        rowWriter default) where
  program := (suppliedRayClassIndexProgram
    P contextEncoding rowWriter).restrictFirstInput
  correct := by
    intro source tuple hsupport
    obtain ⟨representatives, hphysical, hbounded,
      hcoverage⟩ := source.property
    obtain ⟨representative, hmember, htarget,
      hnonzero, hray⟩ := hcoverage tuple hsupport
    have hindex :
        (suppliedRayClassIndexProgram
          P contextEncoding rowWriter).run
            (source.val, List.ofFn tuple) < d := by
      rw [suppliedRayClassIndexProgram_run,
        hrow source.val.1 tuple hsupport,
        hphysical]
      exact (firstNonzeroRowRayIndexProgram_lt_of_match
        P (row source.val.1 tuple)
        representatives
        ⟨representative, hmember,
          htarget, hnonzero, hray⟩).trans_le hbounded
    change (suppliedRayClassIndexProgram
      P contextEncoding rowWriter).run
        (source.val, List.ofFn tuple) =
      (suppliedRayClassLabel P contextEncoding
        rowWriter default source tuple).val
    simp [suppliedRayClassLabel, hindex]

end SymPlGH.Problem.CaiChen
