module

public import SymPlGH.Problem.Qrim.QrimNumberedRowWords
public import SymPlGH.Problem.Qrim.QrimWireTape
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Allocate the named vertices for the compiled Q-rim

Keep each directed return for the two paid coupon placements, and
each underlying return once for its four row cuts. The column
vertices are read from the same wire tape as the width correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_qrimNumberedVertices := natBitEncoding
abbrev B_qrimNumberedVertices := boolBitEncoding
abbrev QrimQrimNumberedVertices.Tip := prodBitEncoding N_qrimNumberedVertices B_qrimNumberedVertices
open QrimQrimNumberedVertices
abbrev qrimPrivateSiteBits := prodBitEncoding B_qrimNumberedVertices Tip
abbrev QrimQrimNumberedVertices.Word := listBitEncoding N_qrimNumberedVertices
abbrev QrimQrimNumberedVertices.Contacts := listBitEncoding qrimContactBits
abbrev Input_qrimNumberedVertices := listBitEncoding qrimIssuedContactRowBits

abbrev QrimNumberedVertices := (List ℕ × List ℕ) × List QrimPrivateWireSite
abbrev qrimNumberedVerticesBits := prodBitEncoding (prodBitEncoding Word Word) (listBitEncoding qrimPrivateSiteBits)

def qrimReturnDartRowProgram : Program (ℕ × List QrimContact) (List ℕ)
    qrimIssuedContactRowBits Word := by
  let arrivals := projectSecond N_qrimNumberedVertices Contacts
  let asReturn := (ofFiniteDomain B_qrimNumberedVertices B_qrimNumberedVertices Bool.not).comp
    ((projectFirst B_qrimNumberedVertices N_qrimNumberedVertices).comp (projectSecond N_qrimNumberedVertices (prodBitEncoding B_qrimNumberedVertices N_qrimNumberedVertices)))
  let returns := (filterFramedList asReturn).comp arrivals
  exact (mapFramedList (projectFirst N_qrimNumberedVertices (prodBitEncoding B_qrimNumberedVertices N_qrimNumberedVertices))).comp returns

private theorem qrimReturnDartRowProgram_run (row : ℕ × List QrimContact) :
    qrimReturnDartRowProgram.run row = (row.2.filter fun p => !p.2.1).map Prod.fst := by
  have selected : ((ofFiniteDomain B_qrimNumberedVertices B_qrimNumberedVertices Bool.not).comp
      ((projectFirst B_qrimNumberedVertices N_qrimNumberedVertices).comp (projectSecond N_qrimNumberedVertices (prodBitEncoding B_qrimNumberedVertices N_qrimNumberedVertices)))).run =
      (fun p : QrimContact => !p.2.1) := rfl
  have name : (projectFirst N_qrimNumberedVertices (prodBitEncoding B_qrimNumberedVertices N_qrimNumberedVertices)).run = Prod.fst := rfl
  simp only [qrimReturnDartRowProgram,Program.comp_run,filterFramedList_run,mapFramedList_run,
    projectSecond_run,selected,name]

def privateColumnSiteProgram : Program QrimWireSite (List QrimPrivateWireSite)
    qrimWireSiteBits (listBitEncoding qrimPrivateSiteBits) :=
  twoWaySumProgram (constant N_qrimNumberedVertices (listBitEncoding qrimPrivateSiteBits) [])
    (singletonFramedList qrimPrivateSiteBits)

private theorem privateColumnSiteProgram_read (rows : List QrimWireSite) :
    rows.flatMap privateColumnSiteProgram.run = rows.filterMap (Sum.elim (fun _ => none) some) := by
  induction rows with
  | nil => rfl
  | cons u rest ih =>
    cases u with
    | inl old => exact ih
    | inr fresh => exact congrArg (fresh :: ·) ih

def qrimPrivateColumnRowProgram :
    Program (ℕ × List QrimContact) (List QrimPrivateWireSite)
      qrimIssuedContactRowBits (listBitEncoding qrimPrivateSiteBits) :=
  (flattenFramedList qrimPrivateSiteBits).comp
    ((mapFramedList privateColumnSiteProgram).comp
      (numberedQrimWireSitesProgram.comp (projectSecond N_qrimNumberedVertices Contacts)))

private theorem qrimPrivateColumnRowProgram_run (row : ℕ × List QrimContact) :
    qrimPrivateColumnRowProgram.run row =
      (numberedQrimWireSitesProgram.run row.2).filterMap (Sum.elim (fun _ => none) some) := by
  simp only [qrimPrivateColumnRowProgram,Program.comp_run,flattenFramedList_run,mapFramedList_run,
    projectSecond_run,← List.flatMap_def,privateColumnSiteProgram_read]

/-- Print the literal directional return list, its underlying edge
keys and all private column vertices from the same counted rows. -/
def numberedQrimVerticesProgram : Program (List (ℕ × List QrimContact)) QrimNumberedVertices
    Input_qrimNumberedVertices qrimNumberedVerticesBits := by
  let darts := (flattenFramedList N_qrimNumberedVertices).comp (mapFramedList qrimReturnDartRowProgram)
  let edges := (dedupFramedList N_qrimNumberedVertices).comp ((mapFramedList divTwo).comp darts)
  let columns := (flattenFramedList qrimPrivateSiteBits).comp (mapFramedList qrimPrivateColumnRowProgram)
  exact (darts.fanout edges).fanout columns

theorem numberedQrimVerticesProgram_darts (rows : List (ℕ × List QrimContact)) :
    (numberedQrimVerticesProgram.run rows).1.1 =
      rows.flatMap (fun row => (row.2.filter fun p => !p.2.1).map Prod.fst) := by
  simp only [numberedQrimVerticesProgram,Program.comp_run,Program.fanout_run,
    flattenFramedList_run,mapFramedList_run,List.flatMap_def]
  rw [List.map_congr_left (fun row _ => qrimReturnDartRowProgram_run row)]

theorem numberedQrimVerticesProgram_columns (rows : List (ℕ × List QrimContact)) :
    (numberedQrimVerticesProgram.run rows).2 =
      rows.flatMap (fun row =>
        (numberedQrimWireSitesProgram.run row.2).filterMap (Sum.elim (fun _ => none) some)) := by
  simp only [numberedQrimVerticesProgram,Program.comp_run,Program.fanout_run,
    flattenFramedList_run,mapFramedList_run,List.flatMap_def]
  rw [List.map_congr_left (fun row _ => qrimPrivateColumnRowProgram_run row)]

theorem numberedQrimVerticesProgram_edges (rows : List (ℕ × List QrimContact)) :
    let view := numberedQrimVerticesProgram.run rows
    view.1.2.Nodup ∧ (∀ e, e ∈ view.1.2 ↔ ∃ d ∈ view.1.1, d/2 = e) := by
  intro view
  change ((dedupFramedList N_qrimNumberedVertices).run
    (List.map (fun d => d/2) view.1.1)).Nodup ∧ _
  refine ⟨dedupFramedList_run_nodup _ _,fun e => ?_⟩
  change e ∈ (dedupFramedList N_qrimNumberedVertices).run (List.map (fun d => d/2) view.1.1) ↔ _
  rw [mem_dedupFramedList_run,List.mem_map]

end SymPlGH.TwoSorted
