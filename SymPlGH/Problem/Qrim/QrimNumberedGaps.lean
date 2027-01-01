module

public import SymPlGH.Problem.Qrim.QrimNumberedContacts
public import SymPlGH.Problem.Original.OriginalStripRailGeometry
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.Finite

/-!
# Number the gaps between original rim caps

Every gap keeps the number and transverse side of its two
original cap tips. The closing gap uses the same first cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open scoped Classical

/-- A rim cap tip: a dart number and its side. -/
abbrev QrimTip := ℕ × Bool
/-- A gap between two rim cap tips. -/
abbrev QrimGap := QrimTip × QrimTip

abbrev N_qrimNumberedGaps := natBitEncoding
abbrev B_qrimNumberedGaps := boolBitEncoding
abbrev Row_qrimNumberedGaps := listBitEncoding qrimContactBits
abbrev QrimNumberedGaps.Tip := prodBitEncoding N_qrimNumberedGaps B_qrimNumberedGaps
open QrimNumberedGaps
/-- The bit encoding of `QrimGap`, as pairs of `Tip` and `Tip`. -/
abbrev qrimGapBits : BitEncoding QrimGap := prodBitEncoding Tip Tip

def qrimGapEntry : Program (QrimContact × QrimContact) QrimGap
    (prodBitEncoding qrimContactBits qrimContactBits) qrimGapBits := by
  let num := projectFirst N_qrimNumberedGaps (prodBitEncoding B_qrimNumberedGaps N_qrimNumberedGaps)
  let prior := num.comp (projectFirst qrimContactBits qrimContactBits)
  let later := num.comp (projectSecond qrimContactBits qrimContactBits)
  let flip := ofFiniteDomain B_qrimNumberedGaps B_qrimNumberedGaps Bool.not
  exact (prior.fanout (parity.comp prior)).fanout (later.fanout (flip.comp (parity.comp later)))

private theorem qrimGapEntry_run (a b : QrimContact) :
    qrimGapEntry.run (a,b) =
      ((a.1,decide (a.1 % 2 = 1)),(b.1,!decide (b.1 % 2 = 1))) := by
  simp [qrimGapEntry,ofFiniteDomain_run]

/-- Emit one physical gap for each contact, even when a spoke's
opposite vertex also occurs elsewhere or the row has one contact. -/
def numberedQrimGapsProgram :
    Program (List QrimContact) (List QrimGap) Row_qrimNumberedGaps (listBitEncoding qrimGapBits) := by
  let self := Program.identity Row_qrimNumberedGaps
  let tail := dropFirstFramedList qrimContactBits
  let first := (takeFramedList qrimContactBits).comp ((constant Row_qrimNumberedGaps N_qrimNumberedGaps 1).fanout self)
  let rotate := (appendFramedList qrimContactBits).comp (tail.fanout first)
  let pair := (zipFramedListsWithDefault qrimContactBits qrimContactBits (0,false,0)).comp (self.fanout rotate)
  exact (mapFramedList qrimGapEntry).comp pair

/-- The gaps program pairs each cap with the next one cyclically. -/
theorem numberedQrimGapsProgram_run (row : List QrimContact) :
    numberedQrimGapsProgram.run row =
      (row.zip (row.drop 1 ++ row.take 1)).map (fun (a,b) =>
        ((a.1,decide (a.1 % 2 = 1)),(b.1,!decide (b.1 % 2 = 1)))) := by
  simp only [numberedQrimGapsProgram,Program.comp_run,mapFramedList_run,Program.fanout_run,
    appendFramedList_run,dropFirstFramedList_run,takeFramedList_run,constant_run,Program.identity_run]
  have size : row.length = (row.drop 1 ++ row.take 1).length := by cases row <;> simp
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ size]
  exact List.map_congr_left (fun ⟨a,b⟩ _ => qrimGapEntry_run a b)

/-- There is one gap per cap. -/
theorem numberedQrimGapsProgram_length (row : List QrimContact) :
    (numberedQrimGapsProgram.run row).length = row.length := by
  rw [numberedQrimGapsProgram_run,List.length_map,List.length_zip]
  cases row <;> simp

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

private theorem port_parity (number : E ↪ ℕ) (d : Dart E) :
    decide (bodyPortNumber number d % 2 = 1) = d.2 := by
  rcases d with ⟨e,direction⟩
  cases direction <;> simp [bodyPortNumber,bodyDartNumber]

/-- The numerical writer uses the old ordered dart row and its
actual transverse side bits. It introduces no new occurrence key. -/
theorem numberedQrimGapsProgram_reads (site : V ↪ ℕ) (number : E ↪ ℕ) (column : V → Bool)
    (word : List (Dart E)) :
    numberedQrimGapsProgram.run (word.map (realQrimContact (G := G) site number column)) =
      (word.zip (word.drop 1 ++ word.take 1)).map (fun (a,b) =>
        ((bodyPortNumber number a,a.2),(bodyPortNumber number b,!b.2))) := by
  rw [numberedQrimGapsProgram_run,← List.map_drop,← List.map_take,← List.map_append,List.zip_map,List.map_map]
  refine List.map_congr_left fun ⟨a,b⟩ _ => ?_
  change ((bodyPortNumber number a,decide (bodyPortNumber number a % 2 = 1)),
    (bodyPortNumber number b,!decide (bodyPortNumber number b % 2 = 1))) = _
  rw [port_parity number a,port_parity number b]

open Set unitInterval

end SymPlGH.TwoSorted
