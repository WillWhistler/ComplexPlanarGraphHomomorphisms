module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntriesP
public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram

/-!
# Positions and local variable counts in the family of a disc

The raw entries store the local compressed expressions. Reading their tokens gives
the exact number of variables, including each letter of a selection. The pass lists
entries in reverse order. We restore family order and keep all pairings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record (kindBits)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}

/-- The number of variables in the local tensors at each position, in family order. -/
def entryVarCounts (F : List (Disc Letter (Piece P) × List Step)) : List (List Step × ℕ) :=
  F.map fun e => (e.2, ((discLocals e.1).flatMap CExpr.varKinds).length)

variable (P) in
/-- Count the variables of all local tensors of one entry. -/
def localVarCountP : Program (List (CExpr P.R.signature)) ℕ (listBitEncoding compressBits) NB :=
  lengthProgram ((flattenFramedList (kindBits P.R.letters)).comp
    (mapFramedList ((varKindsProgram P.R.letters).comp (tokensP (R := P.R)))))

theorem localVarCountP_run (es : List (CExpr P.R.signature)) :
    (localVarCountP P).run es = (es.flatMap CExpr.varKinds).length := by
  simp only [localVarCountP, lengthProgram_run, Program.comp_run, mapFramedList_run, flattenFramedList_run]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, Program.comp_run, tokensP_run,
      varKindsProgram_tokens, List.length_map, List.flatMap_cons, ih]

variable (P) in
/-- Project the position and count the variables of a raw entry. -/
def rawEntryVarCountP : Program (REntry P) (List Step × ℕ) (rentryBits P) (prodBitEncoding stepsBits NB) :=
  let tail : Program (REntry P) (List Step × List (CExpr P.R.signature)) (rentryBits P)
      (prodBitEncoding stepsBits (listBitEncoding compressBits)) :=
    (projectSecond _ _).comp (projectSecond _ _)
  ((projectFirst _ _).fanout ((localVarCountP P).comp (projectSecond _ _))).comp tail

theorem rawEntryVarCountP_run (e : REntry P) :
    (rawEntryVarCountP P).run e = (e.2.2.1, (e.2.2.2.flatMap CExpr.varKinds).length) := by
  simp only [rawEntryVarCountP, Program.comp_run, projectSecond_run, Program.fanout_run,
    projectFirst_run, localVarCountP_run]

/-- Preserve the given order on any program of raw entries. -/
def rawEntryVarCountsP (rs : Program I (List (REntry P)) eI (listBitEncoding (rentryBits P))) :
    Program I (List (List Step × ℕ)) eI (listBitEncoding (prodBitEncoding stepsBits NB)) :=
  (mapFramedList (rawEntryVarCountP P)).comp rs

theorem rawEntryVarCountsP_run (rs : Program I (List (REntry P)) eI (listBitEncoding (rentryBits P))) (x : I) :
    (rawEntryVarCountsP rs).run x =
      (rs.run x).map fun e => (e.2.2.1, (e.2.2.2.flatMap CExpr.varKinds).length) := by
  simp only [rawEntryVarCountsP, Program.comp_run, mapFramedList_run]
  exact List.map_congr_left fun e _ => rawEntryVarCountP_run e

variable (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (wsExp : Program I WordProgram eI programBits)

/-- Read every position. The constant true test keeps even the children of capped pairings. -/
def entryVarCountsP : Program I (List (List Step × ℕ)) eI (listBitEncoding (prodBitEncoding stepsBits NB)) :=
  rawEntryVarCountsP (P := P) (revProgram (rawEntriesP toksP wsExp (constant PB BB true)))

private theorem varEntries_rel {Cat : PlusCatalogue P} {ws : WordProgram}
    {F : List (SDisc P × List Step)} {F' : List (Disc Letter (Piece P) × List Step)}
    (h : List.Forall₂ (EntryRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)) F F') :
    (F.map fun e => (e.2, ((sDiscLocals e.1).flatMap CExpr.varKinds).length)) = entryVarCounts F' := by
  unfold entryVarCounts
  induction h with
  | nil => rfl
  | cons he _ ih =>
    rw [List.map_cons, List.map_cons, ih, he.2, sDiscLocals_rel (Cat := Cat) (ws := ws) he.1]

/-- On tokens spelling a disc, read the full family in forward order. -/
theorem entryVarCountsP_run (x : I) {Cat : PlusCatalogue P} {ws : WordProgram}
    {sd : SDisc P} {d : Disc Letter (Piece P)} (h : DRel Cat ws sd d)
    (ht : toksP.run x = Disc.stoks Cat ws sd) (hw : wsExp.run x = Cat.plusProgram ws) :
    (entryVarCountsP toksP wsExp).run x = entryVarCounts (discPrunedFamily (fun _ => false) d) := by
  obtain ⟨hf, hd⟩ := allTabs_eq (fun _ => true) (constant PB BB true) (fun _ => rfl) (Cat.plusProgram ws)
  have hleaf : ∀ a b, DRel Cat ws a b → sReadCapLeaf Cat ws (fun _ => true = true) a = false := by
    intro a b _
    cases a <;> simp [sReadCapLeaf]
  have hrel := discPrunedFamily_rel (sReadCapLeaf Cat ws (fun _ => true = true)) (fun _ => false)
    hleaf sd d h
  rw [entryVarCountsP, rawEntryVarCountsP_run, revProgram_run, rawEntriesP_run, ht, hw, hf, hd,
    extractP_run, List.reverse_reverse, List.map_map]
  exact varEntries_rel hrel


end SymPlGH.Paper.Section14Record
