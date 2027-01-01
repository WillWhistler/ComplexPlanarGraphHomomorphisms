module

public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackIndexedTransition
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Homogeneous encoded descent entries and one costed step

The scalar clients, finite-type certificate, and machine resets are
fixed in the setup. Each runtime entry contains one retained higher
split. Its descent and preservation certificates are erased by the
restricted encoding. The step program executes the lower
record printer and framed packet-stack append.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Fixed-language resources shared by every entry of one runtime
descent list. -/
structure UniformSourceBuiltPacketDescentSetup
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) where
  certificate : FiniteTypeStructuralCertificate P L
  finiteFrame : L.FiniteFrameAt (d * d)
  higherScalar : Program
    (OriginalMarginalRowContext P L × Fin d) P.K
    (prodBitEncoding
      (originalMarginalRowContextEncoding P L)
      (finBitEncoding d)) P.bitEncoding
  lowerScalar : Program
    (OriginalMarginalRowContext P L × Fin d) P.K
    (prodBitEncoding
      (originalMarginalRowContextEncoding P L)
      (finBitEncoding d)) P.bitEncoding
  malTsev : IsMalTsev operation
  higherReset : PhysicalTypeSearchFullState
    (NumericSwapSequenceContext
      (ExactOriginalRaySource P L higherScalar)) d
  scalarConstant : ℕ
  scalarExponent : ℕ
  lowerOutputSize : ∀ query :
    OriginalMarginalRowContext P L × Fin d,
    P.bitEncoding.size (lowerScalar.run query) ≤
      scalarConstant *
        ((prodBitEncoding
          (originalMarginalRowContextEncoding P L)
          (finBitEncoding d)).size query + 1) ^
            scalarExponent
  rayReset : PublicAdaptivePhysicalFullState P L
  cacheReset : PhysicalTypeSearchFullState
    (ExactOriginalRaySource P L lowerScalar) d
  classReset : PhysicalTypeSearchFullState
    (NumericSwapSequenceContext
      (ExactOriginalRaySource P L lowerScalar)) d

/-- One retained source is admissible for the fixed setup when the
printed lower split is nonterminal and its occupied ray classes are
preserved by the supplied operation. -/
def UniformSourceBuiltPacketDescentSetup.IsUsableEntry
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation)
    (retained : {retained :
      SplitLocalClassRetained P L setup.higherScalar //
      IsValidCompletedRecordDescentAt P L
        setup.higherScalar setup.lowerScalar fallback
          operation retained}) : Prop :=
  let lower :=
    (completedRecordLowerPhysicalSourceProgram P L
      setup.certificate setup.higherScalar setup.lowerScalar
      fallback operation setup.malTsev
        setup.higherReset).run retained
  0 < originalMarginalPrefixArity P L lower.val.1 ∧
  ∀ classId : Fin d,
    PreservesRelation operation
      (OriginalMarginalRayClassFiber P L setup.lowerScalar
        fallback
        ((certifiedPhysicalRayTableSourceProgramAt P L
          setup.finiteFrame fallback operation
          setup.malTsev setup.lowerScalar
          setup.scalarConstant setup.scalarExponent
          setup.lowerOutputSize setup.rayReset).run
            lower).val classId)

/-- Runtime entries share one physical encoding. Both nested subtype
predicates are proof-only. -/
abbrev UniformSourceBuiltPacketDescentEntry
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation) :=
  {retained : {retained :
      SplitLocalClassRetained P L setup.higherScalar //
      IsValidCompletedRecordDescentAt P L
        setup.higherScalar setup.lowerScalar fallback
          operation retained} //
    setup.IsUsableEntry retained}

/-- The bit encoding of `UniformSourceBuiltPacketDescentEntry setup`. -/
noncomputable abbrev uniformSourceBuiltPacketDescentEntryEncoding
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation) :
    BitEncoding (UniformSourceBuiltPacketDescentEntry
      setup) :=
  BitEncoding.restrict
    (completedRecordDescentSourceEncoding P L
      setup.higherScalar setup.lowerScalar fallback
        operation)
    setup.IsUsableEntry

/-- One uniform standard-TM2 step for a physical stack and one
homogeneously encoded retained descent. -/
noncomputable def uniformSourceBuiltPacketDescentStepProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation) :
    Program (OriginalMarginalPacketStack P L ×
      UniformSourceBuiltPacketDescentEntry setup)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding
        (originalMarginalPacketStackEncoding P L)
        (uniformSourceBuiltPacketDescentEntryEncoding setup))
      (originalMarginalPacketStackEncoding P L) := by
  let Stack := originalMarginalPacketStackEncoding P L
  let Source := completedRecordDescentSourceEncoding P L
    setup.higherScalar setup.lowerScalar fallback operation
  let erase : Program _ _
      (uniformSourceBuiltPacketDescentEntryEncoding setup)
      Source :=
    Program.eraseSubtype Source setup.IsUsableEntry
  let pair := (Program.identity Stack).parallel erase
  let printer := completedRecordNextPacketRecordProgram P L
    setup.certificate setup.finiteFrame
      setup.higherScalar setup.lowerScalar fallback
      operation setup.malTsev setup.higherReset
      setup.scalarConstant setup.scalarExponent
      setup.lowerOutputSize setup.rayReset setup.cacheReset
      setup.classReset
  exact (appendPrintedPacketRecordProgram P L Source
    printer).comp pair

/-- The uniform descent step program performs one descent step on the packet stack. -/
@[simp] theorem uniformSourceBuiltPacketDescentStepProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation)
    (stack : OriginalMarginalPacketStack P L)
    (entry : UniformSourceBuiltPacketDescentEntry setup) :
    (uniformSourceBuiltPacketDescentStepProgram setup).run
      (stack, entry) =
    (appendPrintedPacketRecordProgram P L
      (completedRecordDescentSourceEncoding P L
        setup.higherScalar setup.lowerScalar fallback
          operation)
      (completedRecordNextPacketRecordProgram P L
        setup.certificate setup.finiteFrame
        setup.higherScalar setup.lowerScalar fallback
        operation setup.malTsev setup.higherReset
        setup.scalarConstant setup.scalarExponent
        setup.lowerOutputSize setup.rayReset setup.cacheReset
        setup.classReset)).run (stack, entry.val) := by
  simp only [uniformSourceBuiltPacketDescentStepProgram,
    Program.comp_run, Program.parallel_run,
    Program.identity_run, Program.eraseSubtype_run]

end SymPlGH.Problem.CaiChen
