module

public import SymPlGH.Paper.Section14RecordMoveWLPInvAssembly
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvStage

/-!
# The invariants between the stages after the move at an unshaded doubled leaf (proof of Lemma 14.23)

The move of Lemma 14.11 on records (`wlpStep`) at an unshaded doubled leaf of a cleared record that keeps the invariants
between the stages, with sound base-vector forms, returns a record that keeps them, with sound base-vector forms
(`wlpStep_stageInv`), when the emitted vector of (B5) obeys its laws (`LeafRefsLaw`, `LeafLegsLaw`, `LeafMapLegs`,
`LeafFormLaw`, `LeafTypedLaw`, `LeafBelowLaw`, and those on its program, its fixed nodes, its readout and its wires).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The record after the move keeps the invariants between the stages, and its forms are sound.** -/
theorem wlpStep_stageInv (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hI : StageInv K letters r) (hFS : r.FormsSound K Kt) (hS : LeafShape r d)
    (hth : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) → 0 < th.leaves ∨ th = .nil)
    (hl : LeafRefsLaw lk r d) (hL : LeafLegsLaw K lk r d) (hML : LeafMapLegs K lk r d)
    (hFL : LeafFormLaw K Kt (fun v => K.gen v.src v.tgt v.f) lk r d) (hTL : LeafTypedLaw K lk r d)
    (hb : LeafBelowLaw lk r d)
    (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hlkA : ArityAt K (r.program ++ lk.prog r d) (lk.exprs r d))
    (hlkOn : ∀ p, r.program.length ≤ p → p < (r.program ++ lk.prog r d).length →
      MagicBlocks.OnWord letters ((r.program ++ lk.prog r d).word p))
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length)
    (hEb : FormBanks K (r.wlpFE lk d)) (hlkNE : NoEmpty (lk.prog r d)) (h : wlpStep ops lk r d = some r') :
    StageInv K letters r' ∧ r'.FormsSound K Kt := by
  have hF : LeafFaces r d (r.leafU d) := hS.faces
  have hP : LeafForms r d := leafForms_of hFS.2 hF
  obtain ⟨hB', hbelow'⟩ := wlpStep_good hK hI hF hP hl hlkB hlkE hro h
  obtain ⟨hL', hBk', hCF'⟩ := wlpStep_refs_of_stage hI hF hP hl h
  obtain ⟨hCI', hCW', hCL'⟩ := wlpStep_contents hK hI hS hP hl hL hlkB hlkE hro hlkNE h
  obtain ⟨hMF', hFN'⟩ := wlpStep_mapsFree hI hF hP hl h
  obtain ⟨hT', hET', hFI', hFB', hFG', hFS'⟩ :=
    wlpStep_forms ops hrot hK hdim PL M hbl hI hFS hS hP hl hL hML hFL hTL hlkB hlkE hlkOn hro hEb hlkNE h
  have hon' := (wlpStep_programOn hK hbl hI hF hP hl hlkB hlkE hlkOn hro hEb h).1
  have hro' : ∀ x, lk.readout r d = some x → x.2 < r'.program.length := by
    intro x hx
    obtain ⟨U, cz, th, -, -, -, -, -, hprog, -⟩ := wlpStep_all h
    obtain ⟨⟨mx, hmx⟩, -⟩ := wlpContent_ext ops lk r d U (r.wlpNew lk d)
    have := hro x hx
    rw [hprog, hmx, List.length_append]
    show x.2 < (r.program ++ lk.prog r d).length + mx.length
    omega
  obtain ⟨tB, tF, tK, tS, tFN, tKN, tE, tI, tV, tSh⟩ := wlpStep_stageInv_trees hI h hS hro' hth
  have hSt : StageInv K letters r' :=
    { backward := hB'
      treesBelow := tB
      fit := tF
      keyed := tK
      typed := hT'
      exprsBelow := hbelow'
      exprLinear := hL'
      exprBackward := hBk'
      contentsFree := hCF'
      contentItems := hCI'
      stretchesKeyed := tS
      facesNodup := tFN
      keysNodup := tKN
      wordsNonempty := wlp_words_nonempty h hB' hI.wordsNonempty hlkNE
      formItems := hFI'
      mapsFree := hMF'
      formsNodup := hFN'
      formsInBanks := hFB'
      formsGen := hFG'
      exprTyped := hET'
      entriesStart := tE
      fixedArity := wlpStep_fixedArity hK hI hF hP hl hlkB hlkE hlkA h
      programOn := hon'
      itemsOfTrees := tI
      vertexLeaves := tV
      stretchesShaded := tSh
      contentLetters := hCL'
      belowSep := wlpStep_belowSep hI hF hP hl hb h
      contentWord := hCW' }
  exact ⟨hSt, hFS'⟩

/-- **The invariants of the run** follow from those between the stages when the trees are in normal form. -/
theorem runInv_of_stageInv (hI : StageInv K letters r) (hN : r.TreesNormal) : RunInv K r :=
  { backward := hI.backward, normal := hN, treesBelow := hI.treesBelow, fit := hI.fit, keyed := hI.keyed,
    typed := hI.typed, exprsBelow := hI.exprsBelow, exprLinear := hI.exprLinear, exprBackward := hI.exprBackward,
    contentsFree := hI.contentsFree, contentItems := hI.contentItems, stretchesKeyed := hI.stretchesKeyed,
    facesNodup := hI.facesNodup, keysNodup := hI.keysNodup, wordsNonempty := hI.wordsNonempty,
    formItems := hI.formItems, mapsFree := hI.mapsFree, formsNodup := hI.formsNodup,
    formsInBanks := hI.formsInBanks, formsGen := hI.formsGen, exprTyped := hI.exprTyped,
    entriesStart := hI.entriesStart, itemsOfTrees := hI.itemsOfTrees, fixedArity := hI.fixedArity,
    stretchesShaded := hI.stretchesShaded, contentLetters := hI.contentLetters, belowSep := hI.belowSep,
    contentWord := hI.contentWord }

end SymPlGH.Paper.Section14Record
