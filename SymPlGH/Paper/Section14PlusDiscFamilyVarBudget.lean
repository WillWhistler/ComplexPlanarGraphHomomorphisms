module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarEntries
public import SymPlGH.Even.Direct.Route.RouteDomainProgram

/-!
# The local variables of a disc family in order

The decoded list of variable kinds has exactly the total length of the blocks in
the position table, even for inputs without an underlying disc. It therefore
provides a bound for enumerating the indices of each block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB)
open SymPlGH.Record.Direct.CoreProg (revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record (kindBits)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}

variable (P) in
/-- Decode the token program of kinds back to the kinds of one expression. -/
def entryExprKindsP : Program (CExpr P.R.signature) (List (Option (Fin P.R.letters))) compressBits
    (listBitEncoding (optionBitEncoding (finBitEncoding P.R.letters))) :=
  (mapFramedList (ofFiniteDomain (kindBits P.R.letters) (optionBitEncoding (finBitEncoding P.R.letters))
    kindOfCode)).comp ((varKindsProgram P.R.letters).comp (tokensP (R := P.R)))

theorem entryExprKindsP_run (e : CExpr P.R.signature) :
    (entryExprKindsP P).run e = e.varKinds := by
  simp only [entryExprKindsP, Program.comp_run, tokensP_run, varKindsProgram_tokens, mapFramedList_run,
    List.map_map]
  simp [Function.comp_def, ofFiniteDomain_run]

variable (P) in
/-- The variable kinds of the local expressions of a raw entry, concatenated in order. -/
def rawEntryVarKindsP : Program (REntry P) (List (Option (Fin P.R.letters))) (rentryBits P)
    (listBitEncoding (optionBitEncoding (finBitEncoding P.R.letters))) :=
  let es : Program (REntry P) (List (CExpr P.R.signature)) (rentryBits P) (listBitEncoding compressBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  (flattenFramedList (optionBitEncoding (finBitEncoding P.R.letters))).comp
    ((mapFramedList (entryExprKindsP P)).comp es)

theorem rawEntryVarKindsP_run (e : REntry P) :
    (rawEntryVarKindsP P).run e = e.2.2.2.flatMap CExpr.varKinds := by
  simp only [rawEntryVarKindsP, Program.comp_run, projectSecond_run, mapFramedList_run, flattenFramedList_run]
  exact congrArg List.flatten (List.map_congr_left fun a _ => entryExprKindsP_run a)

variable (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (wsExp : Program I WordProgram eI programBits)

/-- All the local variables of the unpruned family in forward order. -/
def entryVarKindsP : Program I (List (Option (Fin P.R.letters))) eI
    (listBitEncoding (optionBitEncoding (finBitEncoding P.R.letters))) :=
  (flattenFramedList (optionBitEncoding (finBitEncoding P.R.letters))).comp
    ((mapFramedList (rawEntryVarKindsP P)).comp
      (revProgram (rawEntriesP toksP wsExp (constant PB BB true))))

private theorem entryVarKindsP_raw (x : I) :
    (entryVarKindsP toksP wsExp).run x =
      ((revProgram (rawEntriesP toksP wsExp (constant PB BB true))).run x).flatMap
        (fun e => e.2.2.2.flatMap CExpr.varKinds) := by
  simp only [entryVarKindsP, Program.comp_run, mapFramedList_run, flattenFramedList_run]
  exact congrArg List.flatten (List.map_congr_left fun a _ => rawEntryVarKindsP_run a)

/-- The sum of the counts is the length of the list on every input. -/
theorem entryVarKindsP_length (x : I) :
    (((entryVarCountsP toksP wsExp).run x).map Prod.snd).sum = ((entryVarKindsP toksP wsExp).run x).length := by
  rw [entryVarCountsP, rawEntryVarCountsP_run, entryVarKindsP_raw]
  generalize (revProgram (rawEntriesP toksP wsExp (constant PB BB true))).run x = es
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

private theorem entryVarKinds_rel {Cat : PlusCatalogue P} {ws : WordProgram}
    {F : List (SDisc P × List Step)} {F' : List (Disc Letter (Piece P) × List Step)}
    (h : List.Forall₂ (EntryRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)) F F') :
    (F.map fun e => rEntry e.1 e.2).flatMap (fun a => a.2.2.2.flatMap CExpr.varKinds) =
      F'.flatMap (fun e => (discLocals e.1).flatMap CExpr.varKinds) := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    simp only [rEntry, sDiscLocals_rel (Cat := Cat) (ws := ws) he.1]

/-- The kinds read at a symbolic disc spelling the given disc. -/
theorem entryVarKindsP_run (x : I) {Cat : PlusCatalogue P} {ws : WordProgram}
    {sd : SDisc P} {d : Disc Letter (Piece P)} (h : DRel Cat ws sd d)
    (ht : toksP.run x = Disc.stoks Cat ws sd) (hw : wsExp.run x = Cat.plusProgram ws) :
    (entryVarKindsP toksP wsExp).run x =
      (discPrunedFamily (fun _ => false) d).flatMap (fun e => (discLocals e.1).flatMap CExpr.varKinds) := by
  obtain ⟨hf, hd⟩ := allTabs_eq (fun _ => true) (constant PB BB true) (fun _ => rfl) (Cat.plusProgram ws)
  have hleaf : ∀ a b, DRel Cat ws a b → sReadCapLeaf Cat ws (fun _ => true = true) a = false := by
    intro a b _
    cases a <;> simp [sReadCapLeaf]
  have hrel := discPrunedFamily_rel (sReadCapLeaf Cat ws (fun _ => true = true)) (fun _ => false)
    hleaf sd d h
  rw [entryVarKindsP_raw, revProgram_run, rawEntriesP_run, ht, hw, hf, hd, extractP_run, List.reverse_reverse]
  exact entryVarKinds_rel hrel


end SymPlGH.Paper.Section14Record
