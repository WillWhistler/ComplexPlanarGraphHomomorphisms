module

public import SymPlGH.Bridge.CanonicalRestrictedActionTableCell
public import SymPlGH.Bridge.FixedGeneratorActionTableLookup

/-!
# Costed bounded action-table lookup by generator label

A fixed generator palette supplies one physical full-grid printer per
label. The unary degree pays for grid construction and restriction.
The label encoding is an explicit fixed-palette resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {X A : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- Return the canonical bounded-square generator action table from
a generator label and unary degree. -/
noncomputable def canonicalRestrictedGeneratorLookupProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    Program (A × ℕ) (List (List P.K))
      (prodBitEncoding aEncoding unaryNatBitEncoding)
      (listBitEncoding (listBitEncoding P.bitEncoding)) := by
  let Input := prodBitEncoding aEncoding unaryNatBitEncoding
  let positions := (canonicalFeatureGridIndexProgram
    (C := X × X)).comp
      (projectSecond aEncoding unaryNatBitEncoding)
  let full := fixedGeneratorActionTableLookupProgram P
    aEncoding generators (canonicalMatrixCoordinates (X := X))
    (canonicalGeneratorOrder (A := A))
  exact (restrictPhysicalFieldTableProgram P).comp
    (positions.fanout full)

/-- The generator lookup program computes the canonical restricted generator. -/
@[simp] theorem canonicalRestrictedGeneratorLookupProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (a : A) (n : ℕ) :
    (canonicalRestrictedGeneratorLookupProgram P aEncoding
      generators).run (a, n) =
        (canonicalRestrictedActionTableProgram P
          (generators a)).run n := by
  simp only [canonicalRestrictedGeneratorLookupProgram,
    Program.comp_run, Program.fanout_run,
    projectSecond_run]
  rw [fixedGeneratorActionTableLookupProgram_run P
    aEncoding generators (canonicalMatrixCoordinates (X := X))
    (canonicalGeneratorOrder (A := A)) a
    (canonicalGeneratorOrder_cover a) n]
  rfl

end SymPlGH.Bridge
