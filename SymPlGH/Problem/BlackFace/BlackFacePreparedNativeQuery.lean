module

public import SymPlGH.Problem.BlackFace.BlackFaceDeterministicRoster

/-!
# The legal oracle query of a prepared native checkerboard

The input bytes are those of the original seeded source and
the literal marked templates. The original drawing and current
witnesses are proof only. The query uses the deterministic graph
and the full original-palette mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Raw_blackFacePreparedNativeQuery := SeededCheckerboardInput P × CheckerboardNativeTemplateBands P
abbrev BlackFacePreparedNativeQuery.rawBits := prodBitEncoding (seededCheckerboardInputBits P) (checkerboardNativeTemplateBandsBits P)
open BlackFacePreparedNativeQuery

/-- Certificates identify each literal row with its original native
operator, its ordered ports, and the drawing of the glued family. -/
def HasPreparedCheckerboardPlacement (raw : Raw_blackFacePreparedNativeQuery (P := P)) : Prop :=
  ∃ pieces : CheckerboardNativePieces raw.1.source.graph raw.1.success raw.1.seed R,
  ∃ logical : ∀ c, Fin (pieces c).width ≃ CheckerboardNativeSocket raw.1.source.graph raw.1.success raw.1.seed c,
    raw.2 = checkerboardNativeBandsFromPieces R raw.1 pieces logical ∧
    Nonempty (checkerboardNativeSeamGraph raw.1.source.graph raw.1.success raw.1.seed R pieces).CompatibleDrawings ∧
    ∀ w, R.CurrentNeutral (checkerboardNativeWireShore raw.1.source.graph raw.1.success w)
      (checkerboardNativeEndCurrent R raw.1.source.graph raw.1.success raw.1.seed pieces w false +
        checkerboardNativeEndCurrent R raw.1.source.graph raw.1.success raw.1.seed pieces w true)

/-- Prepared checkerboard inputs. -/
abbrev PreparedCheckerboardInput := {raw : Raw_blackFacePreparedNativeQuery (P := P) // HasPreparedCheckerboardPlacement R raw}
/-- The bit encoding of prepared checkerboard inputs. -/
abbrev preparedCheckerboardBits := BitEncoding.restrict (rawBits (P := P)) (HasPreparedCheckerboardPlacement R)

theorem legal_prepared (input : PreparedCheckerboardInput R) :
    NativeRailPlacement.Legal R ((checkerboardPreparedNativeRosterProgram P).run input.val) := by
  obtain ⟨⟨source,bands⟩,⟨pieces,logical,records,drawings,currents⟩⟩ := input
  change NativeRailPlacement.Legal R ((checkerboardPreparedNativeRosterProgram P).run (source,bands))
  change bands = checkerboardNativeBandsFromPieces R source pieces logical at records
  rw [records]
  exact checkerboardPreparedNativeRoster_legal R source pieces logical drawings currents

/-- Compile the exact prepared deterministic roster to one legal
original-palette query in the established public encoding. -/
def preparedCheckerboardQueryProgram :
    Program (PreparedCheckerboardInput R) (ResidueInput R) (preparedCheckerboardBits R) (residueInputBits R) :=
  (NativeRailPlacement.queryProgram R).comp
    (((checkerboardPreparedNativeRosterProgram P).restrictInput).certifyOutput (legal_prepared R))

end SymPlGH.Record
