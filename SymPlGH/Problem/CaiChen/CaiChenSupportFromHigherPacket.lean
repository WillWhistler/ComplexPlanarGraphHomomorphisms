module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPositiveMarginalStep
public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayPivotFind

/-!
# Support of the next marginal from the higher row packet

In Cai–Chen's descending construction, a nonzero higher row may sum
to zero. The support of the next marginal is therefore the union of
the higher row classes whose normalized vector has nonzero sum. This
module makes that test source-paid from an exact higher packet. It
does not use a lower marginal scalar client or a lower ray table.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- A standard-TM2 test of the lower support using only the already
printed normalized packet for the higher row. Its input carries the
checked CSP code, suffix, prefix, and all packet work. -/
noncomputable def supportFromHigherPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding)))) :
    Program (OriginalMarginalRowContext P L) Bool
      (originalMarginalRowContextEncoding P L)
      boolBitEncoding := by
  let E := originalMarginalRowContextEncoding P L
  let F := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding F V
  let filled : Program (OriginalMarginalRowContext P L)
      (Fin d × List P.K) E Pair :=
    (optionGetD Pair (default, [])).comp packet
  let vector : Program (OriginalMarginalRowContext P L)
      (List P.K) E V :=
    (projectSecond F V).comp filled
  exact (fieldValueNonzeroProgram P).comp
    (P.fieldListSum.comp vector)

/-- The support program tests whether the packet value is nonzero. -/
@[simp] theorem supportFromHigherPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (packet : Program (OriginalMarginalRowContext P L)
      (Option (Fin d × List P.K))
      (originalMarginalRowContextEncoding P L)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))))
    (context : OriginalMarginalRowContext P L) :
    (supportFromHigherPacketProgram P L default packet).run
      context =
        (fieldValueNonzeroProgram P).run
          ((packet.run context).getD (default, [])).2.sum := by
  rfl

end SymPlGH.Problem.CaiChen
