module

public import SymPlGH.Even.Direct.CompactSLP
public import SymPlGH.Even.Direct.CompactPhi
public import SymPlGH.Even.Direct.TerminalMembers

/-!
# The compressed program at the terminal datum

Lemmas 14.23 and 14.34 (a circle inside an
owner is cut at its first read).

A straight-line program of the keys whose roots read the keys of the recipe words (`KeySLPOK`) gives the compressed
program with the decorated words of the decorated replay (`compactDeco_word_phiOf`), when the recipe words of the
decorated replay read the letters of their keys and the segments of the recipe datum lie at the nodes of the keys. At
the terminal datum of a state (`terminalDatum`: the segments of every recipe word are the keys of its letters,
`letterKey`) both facts hold from the terminal segment facts (`SegFacts`) and the typing of the owner recipes by their
segments (`WordsOK`): the segment nodes of the datum are the keys (`segs_terminal`), and the recipe word of the
decorated replay is its keys read as letters (`derivedWord_terminal`: every segment is a letter node,
`oneLetter_terminal`, and every key lies in the written recipe words, `letterKey_fst_lt`). The cuts of the circles lie
on recipe words (`circleCuts_recipeAddrs`). The letters keyed by their own copies (`repLetters`) are the letters that
the straight-line program writes as fresh letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The compressed program from a straight-line program of the keys -/

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Terminal

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The key of a letter of an owner recipe** without its direction: its letter node and orientation. -/
def termKey (p : MacroState) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × Bool :=
  ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1)

/-- **The letters keyed by their own copies** (Lemma 14.34): the positions of the letters of the owner recipes whose key
is the copy of the letter itself in the decorated replay; the straight-line program writes these as fresh letters. -/
def repLetters (p : MacroState) : List (ℕ × ℕ) :=
  p.1.2.2.flatMap fun v => match v.1 with
    | .inl _ => []
    | .inr e => (e.addresses.flatMap (Expr.posWord p.1.1)).filter fun x =>
        termKey listOne tsrc p v e x == (chainOccs p x.1).getD x.2 (0, false)

/-- **Every key lies in the written recipe words**: a letter of a ribbon, a letter of a copied recipe word, or the empty
word `0`. -/
theorem letterKey_fst_lt (p : MacroState) (d : RecipeDatum) (v : MacroVertex) (r : SymPlGH.Record.Direct.Expr)
    (x : ℕ × ℕ) : (letterKey listOne tsrc p v r x).1 < (derivedChains p d).1.length := by
  have hR := (chainsInv_derived p d).ext.length
  have h0 := zero_lt_ribbonProgram p
  unfold letterKey
  split
  · rename_i k _
    simp only [List.getD_eq_getElem?_getD]
    cases hk : (portSegsZero p v)[k]? with
    | none => simp only [Option.getD_none]; omega
    | some s =>
        simp only [Option.getD_some]
        obtain ⟨q, -, y, hy, e⟩ := mem_portSegsZero (List.mem_of_getElem? hk)
        rw [e]
        have := occs_lt _ _ y hy
        omega
  · simp only [List.getD_eq_getElem?_getD]
    cases hc : (chainOccs p (strandRep listOne tsrc p.1.1 r x).1)[(strandRep listOne tsrc p.1.1 r x).2]? with
    | none => simp only [Option.getD_none]; omega
    | some c =>
        simp only [Option.getD_some]
        have hmem := List.mem_of_getElem? hc
        have e : chainOccs p (strandRep listOne tsrc p.1.1 r x).1 =
            (derivedChains p d).1.occs ((derivedChains p d).2 (strandRep listOne tsrc p.1.1 r x).1) := by
          rw [occs_derivedChains, derivedChains_snd]
          rfl
        rw [e] at hmem
        exact occs_lt _ _ c hmem

variable {listOne tsrc}

/-- **The segment nodes of the terminal datum are the keys.** -/
theorem segs_terminal {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) (rk : ℕ → ℕ → ℕ) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) :
    (terminalSegs listOne tsrc rk p w).map Prod.fst =
      (Expr.posWord p.1.1 w).map fun x => (termKey listOne tsrc p v r x).1 := by
  simp only [terminalSegs, addrOwner_eq hnd hv hr hw, hr, List.map_map]
  rfl

/-- **The cuts of the circles lie on recipe words.** -/
theorem circleCuts_recipeAddrs (rail : Letter → Bool) {p : MacroState} {x : ℕ × ℕ}
    (hx : x ∈ circleCuts listOne tsrc rail p) : x.1 ∈ recipeAddrs p := by
  obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨r, hr, ha⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hx
  exact recipeAddrs_of_owner hv hr ha

/-- The compiled decorated replay extends the written recipe words. -/
theorem ext_chains_prog (dd : MacroState → RecipeDatum) (p : MacroState) :
    Ext (derivedChains p (dd p)).1 (compressDeco (derivedProg dd) wrapperAddr p) :=
  (ext_derivedProg dd p).trans ((ext_append_empty _).trans (ext_compressDeco p (derivedProg dd) wrapperAddr))

/-- **The recipe words of the decorated replay at the terminal datum are their keys read as letters** (Lemma 14.34): the
owner recipes are typed by their segments (`hwords`, the clause `WordsOK` of the laws of the decorated replay), every
segment is a letter node, and the segments are the keys. -/
theorem derivedWord_terminal (rail : Letter → Bool) (NT : NodeTables R.signature) {p : MacroState}
    (hF : SegFacts listOne tsrc p)
    (hwords : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      segDecoWord ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)) =
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) :
    derivedWord (fun _ => terminalDatum listOne tsrc rail NT p) p w =
      (Expr.posWord p.1.1 w).map fun x =>
        keyLetter (derivedChains p (terminalDatum listOne tsrc rail NT p)).1 (termKey listOne tsrc p v r x) := by
  have hsegs := segsAt_terminal (rail := rail) (NT := NT) hF hv hr hw
  have hone : ∀ s ∈ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w),
      ∃ t, ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).node s.1 = .letter t :=
    oneLetter_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) NT hv hr hw
  have hw' := hwords v hv r hr w hw
  rw [segDecoWord_of_letters hone] at hw'
  rw [hsegs, List.map_map] at hw'
  have hext := ext_chains_prog (fun _ => terminalDatum listOne tsrc rail NT p) p
  have hlt := (chainsInv_derived p (terminalDatum listOne tsrc rail NT p)).lt w
  calc derivedWord (fun _ => terminalDatum listOne tsrc rail NT p) p w
      = (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p).word
          (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p w) := (hext.word hlt).symm
    _ = _ := hw'.symm
    _ = _ := List.map_congr_left fun x _ => by
          rw [← keyLetter_ext hext (letterKey_fst_lt listOne tsrc p (terminalDatum listOne tsrc rail NT p) v r x)]
          rfl

end Terminal

end KeyRuns

end SymPlGH.Record.Direct
