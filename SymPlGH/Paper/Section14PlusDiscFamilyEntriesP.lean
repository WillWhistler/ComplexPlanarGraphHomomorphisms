module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntries

/-!
# The entries of the pruned family and their front coordinates, as programs (Lemma 14.36)

From a program of the tokens of a symbolic disc, a program of the word program of the expansion, a program of the
readout test and a program of the keys, the entries of the pruned family of the disc the symbolic disc spells are a
program (`entriesGP`, `entriesGP_run`); with a table of the front coordinates at the positions, so are the front
coordinates of the entries, in the same order (`frontVarsGP`, `frontVarsGP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (windowsOf windowsProgram windowsProgram_run PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}

/-- The key of a position in a table, or the empty list. -/
def fvAt (fvs : List (List Step × List ℕ)) (p : List Step) : List ℕ :=
  ((fvs.find? fun x => decide (x.1 = p)).map Prod.snd).getD []

section Prog

variable (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (wsExp : Program I WordProgram eI programBits)
  (qP : Program Letter Bool PB BB) (b : ℕ)

/-- The two tables of the readout test, as programs. -/
def tfP : Program I (List Bool) eI (listBitEncoding BB) :=
  (mapFramedList (projectFirst BB BB)).comp ((allTabsP qP).comp wsExp)
def tdP : Program I (List Bool) eI (listBitEncoding BB) :=
  (mapFramedList (projectSecond BB BB)).comp ((allTabsP qP).comp wsExp)

/-- **The raw entries of the pruned family**, the last first, as a program. -/
def rawEntriesP : Program I (List (REntry P)) eI (listBitEncoding (rentryBits P)) :=
  (projectFirst _ _).comp ((extractP P).comp (mapWithProgram toksP ((entProgram _).fanout
    ((inProgram toksP).fanout ((inProgram (tfP wsExp qP)).fanout (inProgram (tdP wsExp qP)))))))

theorem rawEntriesP_run (x : I) :
    (rawEntriesP toksP wsExp qP).run x = ((extractP P).run (mElems (toksP.run x)
      (((allTabsP qP).run (wsExp.run x)).map Prod.fst) (((allTabsP qP).run (wsExp.run x)).map Prod.snd))).1 := by
  simp only [rawEntriesP, tfP, tdP, Program.comp_run, projectFirst_run, mapWithProgram_run, Program.fanout_run,
    entProgram_run, inProgram_run, mapFramedList_run, mElems]
  rfl

variable (keysP : Program I (List (List Step × WrapKey)) eI (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)))

/-- **The entries of the pruned family**, the last first, as a program. -/
def entriesGP : Program I (List (DiscEntry P)) eI (listBitEncoding (discEntryBits P)) :=
  let ctx : Program I FinCtx eI finCtxBits :=
    ((windowsProgram b).comp wsExp).fanout (((mapFramedList (projectFirst _ _)).comp keysP).fanout
      ((mapFramedList (projectSecond _ _)).comp keysP))
  mapWithProgram (rawEntriesP toksP wsExp qP) ((finishEntryP b).comp ((entProgram _).fanout (inProgram ctx)))

variable (fvP : Program I (List (List Step × List ℕ)) eI (listBitEncoding (prodBitEncoding stepsBits LNB)))

/-- **The front coordinates of the entries of the pruned family**, in the order of `entriesGP`, as a program. -/
def frontVarsGP : Program I (List (List ℕ)) eI (listBitEncoding LNB) :=
  let pos : Program (REntry P × I) (List Step) _ stepsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (entProgram _)))
  mapWithProgram (rawEntriesP toksP wsExp qP)
    ((optionGetD LNB []).comp ((firstOptionalValueForExistingKey stepsBits LNB).comp
      (pos.fanout (((mapFramedList (projectFirst _ _)).comp (inProgram fvP)).fanout
        ((mapFramedList (projectSecond _ _)).comp (inProgram fvP))))))

end Prog

theorem fvAt_eq (fvs : List (List Step × List ℕ)) (p : List Step) :
    fvAt fvs p = (if (fvs.map Prod.fst).idxOf p < (fvs.map Prod.fst).length then
      (fvs.map Prod.snd)[(fvs.map Prod.fst).idxOf p]? else none).getD [] := by
  induction fvs with
  | nil => simp [fvAt]
  | cons k ks ih =>
      unfold fvAt at ih ⊢
      by_cases h : k.1 = p
      · simp [h, List.idxOf_cons_self]
      · simp only [List.find?_cons, h, decide_false, List.map_cons, List.length_cons]
        rw [ih, List.idxOf_cons_ne _ (fun e => h e)]
        split_ifs with h1 h2 h2 <;> simp_all <;> omega

variable (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Bool)

theorem allTabs_eq (qP : Program Letter Bool PB BB) (hq : ∀ a, qP.run a = Q a) (W : WordProgram) :
    ((allTabsP qP).run W).map Prod.fst = allTabF W Q ∧ ((allTabsP qP).run W).map Prod.snd = allTabD W Q := by
  rw [allTabsP_run Q hq, allTabF_eq, allTabD_eq]
  exact ⟨rfl, rfl⟩

/-- **The program prints the entries of the pruned family of the disc**, the last first, where the tokens are those
of a symbolic disc that spells the disc and every port of the family has at most `b` letters. -/
theorem entriesGP_run (toksP : Program I (List (DTok P)) eI (dtoksBits P))
    (wsExp : Program I WordProgram eI programBits) (qP : Program Letter Bool PB BB) (b : ℕ)
    (keysP : Program I (List (List Step × WrapKey)) eI (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)))
    (hq : ∀ a, qP.run a = Q a) (x : I) {Δs : SDisc P} {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ)
    (ht : toksP.run x = Disc.stoks Cat ws Δs) (hw : wsExp.run x = Cat.plusProgram ws)
    (hport : ∀ e ∈ discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ, e.1.port.length ≤ b) :
    (entriesGP toksP wsExp qP b keysP).run x =
      (discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ).reverse.map (discEntryOf (keysP.run x)) := by
  obtain ⟨hf, hd⟩ := allTabs_eq Q qP hq (Cat.plusProgram ws)
  have he := entries_of_root Cat ws Q (keysP.run x) b h hport
  rw [← he]
  simp only [entriesGP, mapWithProgram_run, Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run,
    rawEntriesP_run, ht, hw, hf, hd, windowsProgram_run, mapFramedList_run]
  apply List.map_congr_left
  intro r _
  exact finishEntryP_run b r _ (keysP.run x)

/-- **The program prints the front coordinates of the entries of the pruned family**, in the order of the entries. -/
theorem frontVarsGP_run (toksP : Program I (List (DTok P)) eI (dtoksBits P))
    (wsExp : Program I WordProgram eI programBits) (qP : Program Letter Bool PB BB)
    (fvP : Program I (List (List Step × List ℕ)) eI (listBitEncoding (prodBitEncoding stepsBits LNB)))
    (hq : ∀ a, qP.run a = Q a) (x : I) {Δs : SDisc P} {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ)
    (ht : toksP.run x = Disc.stoks Cat ws Δs) (hw : wsExp.run x = Cat.plusProgram ws) :
    (frontVarsGP toksP wsExp qP fvP).run x =
      (discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ).reverse.map (fun e => fvAt (fvP.run x) e.2) := by
  obtain ⟨hf, hd⟩ := allTabs_eq Q qP hq (Cat.plusProgram ws)
  have hleaf : ∀ d d', DRel Cat ws d d' →
      sReadCapLeaf Cat ws (fun a => Q a = true) d = readCapLeaf (fun a => Q a = true) d' :=
    fun d d' hd => sReadCapLeaf_rel (fun a => Q a = true) d d' hd
  have hrel := discPrunedFamily_rel (sReadCapLeaf Cat ws (fun a => Q a = true)) (readCapLeaf (fun a => Q a = true))
    hleaf Δs Δ h
  simp only [frontVarsGP, mapWithProgram_run, Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run,
    rawEntriesP_run, ht, hw, hf, hd, mapFramedList_run, projectFirst_run, projectSecond_run,
    firstOptionalValueForExistingKey_run, optionGetD_run]
  rw [extractP_run, List.map_reverse, List.map_reverse, List.map_map]
  congr 1
  have : ∀ (l : List (SDisc P × List Step)) (l' : List (Disc Letter (Piece P) × List Step)),
      List.Forall₂ (EntryRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws)) l l' →
      l.map (fun e => ((if ((fvP.run x).map Prod.fst).idxOf e.2 < ((fvP.run x).map Prod.fst).length then
          ((fvP.run x).map Prod.snd)[((fvP.run x).map Prod.fst).idxOf e.2]? else none).getD [])) =
        l'.map (fun e => fvAt (fvP.run x) e.2) := by
    intro l l' hl
    induction hl with
    | nil => rfl
    | cons hab _ ih => rw [List.map_cons, List.map_cons, ih, fvAt_eq, hab.2]
  rw [← this _ _ hrel]
  rfl

end SymPlGH.Paper.Section14Record
