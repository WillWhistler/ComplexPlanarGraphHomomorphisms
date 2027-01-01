module

public import SymPlGH.Even.Direct.NodeLinesP
public import SymPlGH.Even.Direct.TD.TDKappaP

/-!
# The sort nodes of a decorated program as a program

Lemma 14.36, with the keys of the typed tables (Lemmas 14.24 and 14.37) and the start readers of the labels
(Lemma 14.34).

For a test `g` of the labelled letters that does not see the orientation of a letter beyond its dual, a node passes
when every letter of its word passes. Masking the letter nodes that pass (`sortMask`) leaves in the word of every node
exactly its letters that fail (`word_map_sortMask`), so a node passes exactly when its masked word is empty, and the
table of these flags is the line table of the erased masked program at the test that fails everywhere
(`sortFlagTable`, `sortFlagTable_getD`). As a program (`sortFlagTableProgram`), the mask is one map over the nodes with the
environment of the test attached, then one pass of the line table.

The test of the start sorts (`startSortGood`) compares the readers of a letter and of its dual with the readers of the
start reader of its label, read off the environment of the typing table (`envStart`); it is computed by
`startSortGoodProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB dCB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run eraseProgram
  eraseProgram_run andP andP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-! ## The masked program -/

section Mask

variable (g : Letter × (ℕ × ℕ) → Bool)

/-- **The mask of a node**: a letter node whose labelled letter passes the test becomes the empty node. -/
def sortMask : DecoNode → DecoNode
  | .letter p => if g p then .empty else .letter p
  | n => n

/-- The node of a masked program is the masked node. -/
theorem node_map_sortMask (P : DecoProgram) (i : ℕ) :
    DecoProgram.node (P.map (sortMask g)) i = sortMask g (P.node i) := by
  unfold DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl

/-- **The masked program keeps in the word of every node exactly its letters that fail the test**, when the test does
not tell a labelled letter from its dual. -/
theorem word_map_sortMask (hg : ∀ p, g (dualLabelled p) = g p) (P : DecoProgram) (i : ℕ) :
    DecoProgram.word (P.map (sortMask g)) i = (P.word i).filter fun d => !g d.erase := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [DecoProgram.word_eq_node, DecoProgram.word_eq_node P i, node_map_sortMask]
  have hw : (fun j => if j < i then DecoProgram.word (P.map (sortMask g)) j else []) =
      fun j => if j < i then (P.word j).filter (fun d => !g d.erase) else [] := by
    funext j
    split_ifs with hj
    · exact ih j hj
    · rfl
  rw [hw]
  have hdual : ∀ t : DecoLetter, (!g (DecoLetter.dual t).erase) = !g t.erase := fun t => by
    rw [DecoLetter.erase_dual, hg]
  cases P.node i with
  | empty => rfl
  | letter p =>
      by_cases h : g p
      · simp [sortMask, h, DecoNode.read, DecoLetter.erase]
      · simp [sortMask, h, DecoNode.read, DecoLetter.erase]
  | cat j k =>
      simp only [sortMask, DecoNode.read, List.filter_append]
      split_ifs <;> simp
  | dual j =>
      simp only [sortMask, DecoNode.read]
      split_ifs
      · rw [List.filter_map, List.filter_reverse]
        congr 2
        apply List.filter_congr
        intro t _
        exact (hdual t).symm
      · rfl
  | deco h j =>
      simp only [sortMask, DecoNode.read]
      split_ifs
      · rw [List.filter_map]
        rfl
      · rfl

/-- **The table of the flags of the nodes**: the line table of the erased masked program at the test that fails
everywhere, so a node passes exactly when its masked word is empty. -/
def sortFlagTable (P : DecoProgram) : List Bool :=
  lineTable (fun _ => false) (eraseDecorated (P.map (sortMask g)))

/-- **The flag of a node of the program is `true` exactly when every letter of its word passes the test.** -/
theorem sortFlagTable_getD (hg : ∀ p, g (dualLabelled p) = g p) (P : DecoProgram) {i : ℕ} (hi : i < P.length) :
    (sortFlagTable g P).getD i false = true ↔ ∀ d ∈ P.word i, g d.erase = true := by
  have hlen : i < (sortFlagTable g P).length := by
    have h := foldl_lineFlagStep (fun _ => false) (eraseDecorated (P.map (sortMask g))) []
    simp only [List.map_nil] at h
    rw [sortFlagTable, lineTable, h, List.length_map, WordProgram.length_readsFrom]
    simp [eraseDecorated, hi]
  rw [List.getD_eq_getElem _ _ hlen, ← List.getD_eq_getElem _ true hlen, sortFlagTable, lineTable_getD, lineFlag_iff,
    ← word_eraseDecorated, word_map_sortMask g hg]
  constructor
  · intro h d hd
    by_contra hn
    have hmem : d.1 ∈ (((P.word i).filter fun d => !g d.erase).map Prod.fst) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hd, by simpa using hn⟩)
    exact Bool.false_ne_true (h _ hmem).1
  · intro h y hy
    obtain ⟨d, hd, -⟩ := List.mem_map.mp hy
    obtain ⟨hd, hn⟩ := List.mem_filter.mp hd
    simp [h d hd] at hn

end Mask

/-! ## The mask and the table as programs -/

section Program

variable {E : Type} (EB : BitEncoding E) (g : E → Letter × (ℕ × ℕ) → Bool)
  (gP : Program (DecoNode × E) Bool (prodBitEncoding decoNodeBits EB) BB)
  (g_run : ∀ p e, gP.run (.letter p, e) = g e p)

/-- **The mask of a node as a program**, its environment attached. -/
def sortMaskNodeProgram : Program (DecoNode × E) DecoNode (prodBitEncoding decoNodeBits EB) decoNodeBits :=
  let I := prodBitEncoding decoNodeBits EB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (decoCodeProgram.comp (projectFirst decoNodeBits EB))
  ifProgram (andP (equal.comp (tag.fanout (constant I NB 1))) gP) (constant I decoNodeBits .empty)
    (projectFirst decoNodeBits EB)

include g_run in
/-- Running the program `sortMaskNodeProgram EB gP` on `(nd, e)` returns `sortMask (g e) nd`. -/
theorem sortMaskNodeProgram_run (nd : DecoNode) (e : E) : (sortMaskNodeProgram EB gP).run (nd, e) = sortMask (g e) nd := by
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨j, k⟩ | j | ⟨h, j⟩
  · simp [sortMaskNodeProgram, sortMask, decoNodeCode, equal_run]
  · have := g_run ((x, o), (y, z)) e
    by_cases hg : g e ((x, o), (y, z)) <;>
      simp [sortMaskNodeProgram, sortMask, decoNodeCode, equal_run, this, hg]
  · simp [sortMaskNodeProgram, sortMask, decoNodeCode, equal_run]
  · simp [sortMaskNodeProgram, sortMask, decoNodeCode, equal_run]
  · simp [sortMaskNodeProgram, sortMask, decoNodeCode, equal_run]

/-- **The table of the flags of the nodes as a program** (`sortFlagTable`): the mask mapped over the nodes with the
environment attached, the erasure, and one pass of the line table. -/
def sortFlagTableProgram : Program (DecoProgram × E) (List Bool) (prodBitEncoding decoProgramBits EB) (listBitEncoding BB) :=
  (lineTableProgram (fun _ => false) (constant _ BB false) (fun _ => rfl)).comp
    (eraseProgram.comp ((mapFramedList (sortMaskNodeProgram EB gP)).comp (attachRetainedToFramedList decoNodeBits EB)))

include g_run in
/-- Running the program `sortFlagTableProgram EB gP` on `(P, e)` returns `sortFlagTable (g e) P`. -/
theorem sortFlagTableProgram_run (P : DecoProgram) (e : E) : (sortFlagTableProgram EB gP).run (P, e) = sortFlagTable (g e) P := by
  simp only [sortFlagTableProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    eraseProgram_run, sortFlagTable]
  rw [show ((sortMaskNodeProgram EB gP).run ∘ fun entry => (entry, e)) = sortMask (g e) from
    funext fun nd => sortMaskNodeProgram_run EB g gP g_run nd e]
  exact lineTableProgram_run (fun _ => false) (constant PB BB false) _ _

end Program

/-! ## The test of the start sorts -/

section Starts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (rc : Fin R₀.letters → ℕ)

/-- **The test of the start sorts**: a letter and its dual have as many readers as the start reader of the label,
read off the environment of the typing table. -/
def startSortGood (env : TEnv R₀ H) (p : Letter × (ℕ × ℕ)) : Bool :=
  decide (rc (X.letterOf p.1) = rc (envStart X env p.2).2 ∧
    rc (X.letterOf (dualLetter p.1)) = rc (envStart X env p.2).2)

omit [Fintype H] in
/-- The test of the start sorts does not tell a labelled letter from its dual. -/
theorem startSortGood_dual (env : TEnv R₀ H) (p : Letter × (ℕ × ℕ)) :
    startSortGood X rc env (dualLabelled p) = startSortGood X rc env p := by
  obtain ⟨⟨a, o⟩, lab⟩ := p
  simp only [startSortGood, dualLabelled, dualLetter, Bool.not_not]
  rw [decide_eq_decide]
  exact and_comm

/-- **The test of the start sorts as a program**, at a letter node with the environment attached. -/
def startSortGoodProgram : Program (DecoNode × TEnv R₀ H) Bool (prodBitEncoding decoNodeBits (tenvBits R₀ H)) BB :=
  let n := R₀.letters
  let I := prodBitEncoding decoNodeBits (tenvBits R₀ H)
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectFirst _ _)
  let envProgram : Program _ (TEnv R₀ H) I (tenvBits R₀ H) := projectSecond _ _
  let skP : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp envProgram))
  let svP : Program _ (List (H × Fin n)) I (listBitEncoding (startBits R₀ H)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp envProgram)))
  let progP : Program _ DecoProgram I decoProgramBits :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp envProgram)))
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let a3 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let o : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let dfP : Program _ (Fin n) I (finBitEncoding n) := (labelDefaultProgram X letterP).comp (progP.fanout (a2.fanout a3))
  let stP : Program _ (H × Fin n) I (startBits R₀ H) :=
    (ofFiniteDomain (prodBitEncoding (optionBitEncoding (startBits R₀ H)) (finBitEncoding n)) (startBits R₀ H)
      fun z : Option (H × Fin n) × Fin n => z.1.getD (1, z.2)).comp
      (((firstOptionalValueForKey (prodBitEncoding NB NB) (startBits R₀ H)).comp ((a2.fanout a3).fanout
        (skP.fanout svP))).fanout dfP)
  let rcS : Program _ ℕ I NB := (ofFiniteDomain (startBits R₀ H) NB fun z : H × Fin n => rc z.2).comp stP
  let rcL (b : Program _ Bool I BB) : Program _ ℕ I NB :=
    getDP (letterP.comp (a1.fanout b)) (constant I (listBitEncoding NB) (List.ofFn rc)) 0
  let no : Program _ Bool I BB := (ofFiniteDomain BB BB fun b : Bool => !b).comp o
  andP (equal.comp ((rcL o).fanout rcS)) (equal.comp ((rcL no).fanout rcS))

include letter_run in
/-- Running the program `startSortGoodProgram X letterP rc` on `(.letter p, env)` returns `startSortGood X
rc env p`. -/
theorem startSortGoodProgram_run (p : Letter × (ℕ × ℕ)) (env : TEnv R₀ H) :
    (startSortGoodProgram X letterP rc).run (.letter p, env) = startSortGood X rc env p := by
  have hrc : ∀ x : Letter, (List.ofFn rc).getD (letterP.run x) 0 = rc (X.letterOf x) := fun x => by
    rw [letter_run, List.getD_eq_getElem _ _ (by simp)]
    simp
  obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
  obtain ⟨tab, tw, sk, sv, Q⟩ := env
  have h1 := hrc (x, o)
  have h2 := hrc (x, !o)
  simp only [startSortGoodProgram, andP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    decoCodeProgram_run, decoNodeCode, constant_run, getDP_run, ofFiniteDomain_run, firstOptionalValueForKey_run,
    labelDefaultProgram_run X letterP letter_run, equal_run, h1, h2]
  simp only [startSortGood, envStart, dualLetter]
  exact (Bool.decide_and _ _).symm

end Starts

end SymPlGH.Record.Direct
