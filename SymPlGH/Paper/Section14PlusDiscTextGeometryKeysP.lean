module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryWrapP
public import SymPlGH.Paper.Section14PlusWrapShiftNodes
public import SymPlGH.Even.Direct.Core.CoreWordLens
public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The keys of the wraps of a node, from the keys at the leaf zero (Lemma 14.36)

The keys of the disc of a node (`Record.wrapKeys`) are those of its entries whose string is not empty. In a closed run
the string of every entry has the length of the node of its key (`Record.GoodE`), so the keys are the keys of all the
entries whose node has a word that is not empty (`Record.wrapKeys_eq_filter`); and the keys of a node standing at the
leaf `o` are those at the leaf zero moved by `o` (`Record.wrapEs_key_program`). So the keys are computed from the keys
at the leaf zero, the offset and the lengths of the words of the program of the expansion (`wrapKeysFilterP`,
`Record.wrapKeys_of_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens wordLens_eq nsB)
open SymPlGH.Record.Direct.CompileProg (ltP ltP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-- A `filterMap` that keeps the entries passing a test on their image is a filter of the image. -/
theorem filterMap_eq_filter_map {α β : Type} (f : α → β) (t : α → Prop) [DecidablePred t] (u : β → Bool)
    (l : List α) (h : ∀ a ∈ l, (u (f a) = true ↔ t a)) :
    l.filterMap (fun a => if t a then some (f a) else none) = (l.map f).filter u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      rw [List.filterMap_cons, List.map_cons, List.filter_cons,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      by_cases hta : t a
      · simp [hta, ha.mpr hta]
      · have : u (f a) = false := by
          cases hu : u (f a)
          · rfl
          · exact absurd (ha.mp hu) hta
        simp [hta, this]

theorem getD_wordLens (ws : WordProgram) (k : ℕ) : (wordLens ws).getD k 0 = (ws.word k).length := by
  rw [wordLens_eq]
  simp only [WordProgram.word, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws.reads[k]? <;> rfl

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

section Closed

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **The keys of a node are the keys of its entries whose node has a word that is not empty.** -/
theorem Record.wrapKeys_eq_filter {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) :
    Record.wrapKeys Cat K r leg i o =
      (geomKeys (Record.wrapEs Cat K r leg i o).1).filter fun y => decide (0 < Record.flen Cat K r y.2.1) := by
  have hg := (Record.wrapEs_sound Cat K r leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs i o hn).1 Δ hΔ
  unfold Record.wrapKeys geomKeys
  have : ∀ e : GeomEntry, (if e.2.1 = [] then none else some (e.1, e.2.2)) =
      (if ¬ e.2.1 = [] then some (e.1, e.2.2) else none) := by
    intro e; by_cases h : e.2.1 = [] <;> simp [h]
  simp only [this]
  apply filterMap_eq_filter_map
  intro e he
  have hl := (hg e he).1
  simp only [decide_eq_true_eq, ← hl, List.length_pos_iff]

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **The keys of a node standing at the leaf `o`**, from its keys at the leaf zero: moved by `o`, those with a node
whose word is not empty. -/
theorem Record.wrapKeys_of_zero {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) :
    Record.wrapKeys Cat K r leg i o =
      (shiftWrapKeysP.run (o, geomKeys (Record.wrapEs Cat K r leg i 0).1)).filter
        fun y => decide (0 < Record.flen Cat K r y.2.1) := by
  rw [Record.wrapKeys_eq_filter Cat K r leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs hn hΔ,
    (Record.wrapEs_key_program Cat K r leg i o).1]

end Closed

/-! ## The filter as a program -/

/-- **The keys whose node has a word that is not empty**, from the lengths of the words of the program. -/
def wrapKeysFilterP : Program (List ℕ × List (List Step × OccKey)) (List (List Step × OccKey))
    (prodBitEncoding nsB geomKeysBits) geomKeysBits :=
  let entB := prodBitEncoding stepsBits wrapKeyBits
  let inB := prodBitEncoding nsB geomKeysBits
  let node : Program ((List Step × OccKey) × (List ℕ × List (List Step × OccKey))) ℕ (prodBitEncoding entB inB) NB :=
    (projectFirst NB _).comp ((projectSecond stepsBits wrapKeyBits).comp (projectFirst entB inB))
  let lens : Program ((List Step × OccKey) × (List ℕ × List (List Step × OccKey))) (List ℕ)
      (prodBitEncoding entB inB) nsB :=
    (projectFirst nsB geomKeysBits).comp (projectSecond entB inB)
  CoreProg.filterWithProgram (projectSecond nsB geomKeysBits) (ltP (natProgram 0) (getDP node lens 0))

theorem wrapKeysFilterP_run (lens : List ℕ) (ks : List (List Step × OccKey)) :
    wrapKeysFilterP.run (lens, ks) = ks.filter fun y => decide (0 < lens.getD y.2.1 0) := by
  simp only [wrapKeysFilterP, CoreProg.filterWithProgram_run, ltP_run, natProgram_run, getDP_run, Program.comp_run,
    projectFirst_run, projectSecond_run]

/-- **The keys of a node**, from the lengths of the words of the program of the expansion, its offset and its keys at
the leaf zero. -/
def wrapKeysOfZeroP : Program (List ℕ × (ℕ × List (List Step × OccKey))) (List (List Step × OccKey))
    (prodBitEncoding nsB (prodBitEncoding NB geomKeysBits)) geomKeysBits :=
  wrapKeysFilterP.comp ((projectFirst _ _).fanout (shiftWrapKeysP.comp (projectSecond _ _)))

theorem wrapKeysOfZeroP_run (lens : List ℕ) (o : ℕ) (ks : List (List Step × OccKey)) :
    wrapKeysOfZeroP.run (lens, (o, ks)) =
      (shiftWrapKeysP.run (o, ks)).filter fun y => decide (0 < lens.getD y.2.1 0) := by
  simp only [wrapKeysOfZeroP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wrapKeysFilterP_run]

section Closed2

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **The program computes the keys of a node** standing at the leaf `o`, from the lengths of the words of the program
of the expansion and its keys at the leaf zero. -/
theorem Record.wrapKeysOfZeroP_keys {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) :
    wrapKeysOfZeroP.run (wordLens (Cat.plusProgram r.program), (o, geomKeys (Record.wrapEs Cat K r leg i 0).1)) =
      Record.wrapKeys Cat K r leg i o := by
  rw [wrapKeysOfZeroP_run, Record.wrapKeys_of_zero Cat K r leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs hn hΔ]
  congr 1
  funext y
  rw [getD_wordLens]
  rfl

end Closed2

end SymPlGH.Paper.Section14Composite
