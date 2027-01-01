module

public import SymPlGH.Even.Direct.StrandKeyRoute
public import SymPlGH.Even.Direct.Cut.CutStartLetters

/-!
# The representative of the strand of a letter of an owner

Lemma 14.34 (a strand meeting no port starts at the copy of its first letter). At a terminal
state the strand of a letter of an owner recipe is represented by the place of the first place of the target on its
strand, on the ribbon of its port, or, on a strand meeting no place of the target, by its first letter (`keyRep`). The
start of the representative is the label of the node of the key of the letter (`repStart_keyRep`); the letter at an end
of an owner and its start in the decorated replay are the letter of the recipe word and that label
(`endLetter_own_key`), so at every end of the letter the letter and the start read from the representative are those
of the decorated replay (`startLetterOf_keyRep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- **The representative of the strand of a letter of an owner recipe** (Lemma 14.34): the place of the first place of
the target on its strand, on the ribbon of its port, or the first letter of a strand meeting no place of the target. -/
def keyRep (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (v : MacroVertex) (r : Recipe)
    (x : ℕ × ℕ) : StartRep :=
  match portIndex listOne tsrc p.1.1 r x with
  | some k => .port ((v.2.flatMap (portPlaces p)).getD k (0, 0)).1 ((v.2.flatMap (portPlaces p)).getD k (0, 0)).2
  | none => .virt (strandRep listOne tsrc p.1.1 r x)

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **A representative by a first letter is a letter of a recipe word.** -/
theorem keyRep_virt {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : x ∈ Expr.positions p.1.1 r) {y : ℕ × ℕ} (h : keyRep listOne tsrc p v r x = .virt y) :
    y.1 ∈ recipeAddrs p ∧ y.2 < (p.1.1.word y.1).length := by
  unfold keyRep at h
  split at h
  · cases h
  · cases h
    obtain ⟨hyR, -⟩ := strandRep_spec (listOne := listOne) (tsrc := tsrc) (ws := p.1.1) hx
    obtain ⟨hw, hj⟩ := mem_addresses_of_mem hyR
    exact ⟨recipeAddrs_of_owner hv hr hw, hj⟩

/-- **The start of the representative is the label of the strand of the letter** (Lemma 14.34): the label of the place
of the port its strand first meets, or the fresh label of the copy of its first letter. -/
theorem repStart_keyRep (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) :
    repStart p (keyRep listOne tsrc p v r x) = startLabel listOne tsrc p v r x := by
  unfold keyRep
  cases hk : portIndex listOne tsrc p.1.1 r x with
  | none =>
      simp only
      exact (start_fresh hv hr hx hk).2.symm
  | some k =>
      simp only
      obtain ⟨y, b, hyb, -⟩ := portIndex_some hk
      have hk1 : k < (v.2.flatMap (portLabels p)).length := by
        rw [length_portLabels_tgt hF hv hr]
        exact (List.getElem?_eq_some_iff.mp hyb).1
      have hlenP : (v.2.flatMap (portPlaces p)).length = (v.2.flatMap (portLabels p)).length := by
        simpa using congrArg List.length (positionLabel_portPlaces hF hv)
      have hk2 : k < (v.2.flatMap (portPlaces p)).length := hlenP ▸ hk1
      have hk3 : k < (portSegsZero p v).length := by
        have := hk1
        rw [portLabels_eq_portSegsZero hF.wf hv, List.length_map] at this
        exact this
      have e1 := congrArg (fun L => L[k]?) (positionLabel_portPlaces hF hv)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk2, Option.map_some] at e1
      rw [portLabels_eq_portSegsZero hF.wf hv, List.getElem?_map, List.getElem?_eq_getElem hk3] at e1
      simp only [Option.map_some, Option.some.injEq] at e1
      unfold repStart startLabel letterKey
      rw [hk]
      simp only
      rw [List.getD_eq_getElem _ _ hk2, List.getD_eq_getElem _ _ hk3, Prod.mk.eta, e1, Option.getD_some]

/-- **The letter and the start at an end of an owner** in the decorated replay of a terminal state are the letter of
its recipe word and the label of the node of its key (Lemma 14.34). -/
theorem endLetter_own_key (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {y : ℕ × ℕ} (hy : y ∈ Expr.positions p.1.1 r) (b : Bool) :
    (endLetter (termDeco NT listOne tsrc rail p) p (.own y b)).1 = Expr.letterOf p.1.1 y ∧
      (endLetter (termDeco NT listOne tsrc rail p) p (.own y b)).2.1 = startLabel listOne tsrc p v r y := by
  have hya : y.1 ∈ r.addresses := Expr.addr_of_mem_positions p.1.1 hy
  have hw : y.1 ∈ recipeAddrs p := recipeAddrs_of_owner hv hr hya
  have hyj : y.2 < (p.1.1.word y.1).length := (mem_addresses_of_mem hy).2
  have hword := word_prog_derivedRa NT (fun _ => terminalDatum listOne tsrc rail NT p) p hw
  have hsegs : (terminalDatum listOne tsrc rail NT p).segs y.1 = (Expr.posWord p.1.1 y.1).map fun x =>
      ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
        (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2) := by
    simp only [terminalDatum, terminalSegs, addrOwner_eq hF.nodup hv hr hya, hr]
  set WD := ((termDeco NT listOne tsrc rail p).prog p).word ((termDeco NT listOne tsrc rail p).raOf p y.1)
    with hWD
  have hlenWD : WD.length = (p.1.1.word y.1).length := by
    have := congrArg List.length hword
    simp only [List.length_map] at this
    rw [show ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p y.1) = WD from rfl] at this
    rw [this, recipeLabelled, List.length_map, List.length_zipIdx]
  have hjW : y.2 < WD.length := by rw [hlenWD]; exact hyj
  have hat := congrArg (fun l => l[y.2]?) hword
  rw [show ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
    (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p y.1) = WD from rfl, List.getElem?_map,
    List.getElem?_eq_getElem hjW, Option.map_some, recipeLabelled, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hyj, Option.map_some, Option.map_some, Option.some.injEq] at hat
  dsimp only at hat
  simp only [Nat.zero_add] at hat
  rw [hsegs, List.getElem?_map, Expr.getElem?_posWord p.1.1 hyj, Option.map_some, Option.map_some,
    Option.getD_some] at hat
  have hend : endLetter (termDeco NT listOne tsrc rail p) p (.own y b) = WD[y.2] := by
    change WD.getD y.2 ((0, false), (0, 0), []) = WD[y.2]
    exact List.getD_eq_getElem _ _ hjW
  rw [hend]
  have h1 := congrArg Prod.fst hat
  have h2 := congrArg Prod.snd hat
  simp only [DecoLetter.erase, Prod.mk.eta] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    unfold Expr.letterOf
    rw [List.getD_eq_getElem _ _ hyj]
  · rw [h2]
    rfl

/-- **At every end of a letter of an owner the letter and the start read from the representative of its strand are
those of the decorated replay** (Lemma 14.34). -/
theorem startLetterOf_keyRep (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) (b : Bool) :
    startLetterOf p (.own x b) (keyRep listOne tsrc p v r x) =
      ((endLetter (termDeco NT listOne tsrc rail p) p (.own x b)).1,
        (endLetter (termDeco NT listOne tsrc rail p) p (.own x b)).2.1) := by
  obtain ⟨h1, h2⟩ := endLetter_own_key (NT := NT) (rail := rail) hF hv hr hx b
  rw [h1, h2]
  unfold startLetterOf endRawLetter
  rw [repStart_keyRep hF hv hr hx]

end Terminal

end CutGraph

end SymPlGH.Record.Direct
