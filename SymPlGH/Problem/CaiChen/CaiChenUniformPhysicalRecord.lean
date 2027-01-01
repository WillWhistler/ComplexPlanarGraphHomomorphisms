module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherScalarSuccessorTrace
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketStatefulSource
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Scalar-independent physical record for a completed marginal split

The runtime record stores the complete physical ray table, ambient
support-frame rows, and type cache. Exactness of a scalar client and
all frame/cache validity facts remain semantic predicates. The record
type and its encoding do not depend on a scalar program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Physical fields retained after one original-marginal split. The
ray table carries a proof-erased completeness certificate; frame and
cache properties are separate logical resources. -/
abbrev OriginalMarginalPhysicalRecord
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  OriginalRaySource P L ×
    (SplitLocalClassState d × SplitLocalClassCache d)

/-- The bit encoding of `OriginalMarginalPhysicalRecord P L`. -/
noncomputable def originalMarginalPhysicalRecordEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalMarginalPhysicalRecord P L) :=
  prodBitEncoding (originalRaySourceEncoding P L)
    (prodBitEncoding (splitLocalClassStateEncoding d)
      (splitLocalClassCacheEncoding d))

/-- Erase the certificate tied to one fixed scalar client while
preserving every physical bit of the completed split. -/
noncomputable def completedHigherPhysicalRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (SplitLocalClassRetained P L scalar)
      (OriginalMarginalPhysicalRecord P L)
      (splitLocalClassRetainedEncoding P L scalar)
      (originalMarginalPhysicalRecordEncoding P L) := by
  let Source := exactOriginalRaySourceEncoding P L scalar
  let Raw := originalRaySourceEncoding P L
  let State := splitLocalClassStateEncoding d
  let Cache := splitLocalClassCacheEncoding d
  let Tail := prodBitEncoding State Cache
  let source : Program _ _
      (splitLocalClassRetainedEncoding P L scalar) Source :=
    projectFirst Source Tail
  let tail : Program _ _
      (splitLocalClassRetainedEncoding P L scalar) Tail :=
    projectSecond Source Tail
  let erase : Program (ExactOriginalRaySource P L scalar)
      (OriginalRaySource P L) Source Raw :=
    Program.eraseSubtype Raw
      (HasExactOriginalRayScalar P L scalar)
  exact (erase.comp source).fanout tail

/-- The physical record program computes the completed higher record. -/
@[simp] theorem completedHigherPhysicalRecordProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (retained : SplitLocalClassRetained P L scalar) :
    (completedHigherPhysicalRecordProgram P L scalar).run
      retained = (retained.1.val, retained.2) := by
  rfl

end SymPlGH.Problem.CaiChen
