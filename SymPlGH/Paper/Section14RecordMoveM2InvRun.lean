module

public import SymPlGH.Paper.Section14RecordMoveM2InvChain
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The parts of the record after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

With the parts of the contraction named in `Section14RecordMoveM2Op` (`Record.m2Ra`, `Record.m2Fz`, `Record.m2Wy`,
`Record.m2Tx`, `Record.m2Tx'`, `Record.m2Nf`, `Record.m2Pn`, `Record.m2CupFace`, `Record.m2Form`, `Record.m2CupE`,
`Record.m2Pos`): the record after the move has the program of the normal form (`m2Core_program_eq`); its expressions are the old ones,
then a chain of cups of the pieces on the content of the face of `ra` and one on the map of its form
(`m2Core_exprs`); the face of `ra` takes the last cup of the first chain as its content (`m2Core_contents`); the old form
of that content gives way to the form of the last cups (`m2Core_forms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The invariants of the run but the items and letters of the contents**: those of `RunInv`, with the contents
only known to be vectors with items (`contentLegs`). They hold after the rotation of a content, before its reading is
matched again. -/
structure RunInvCore (K : RecordKit) (r : Record) : Prop where
  backward : Backward r.program
  normal : r.TreesNormal
  treesBelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length
  fit : ∀ t ∈ r.trees, t.ReadoutsFit r.program
  keyed : r.ItemsKeyed
  typed : r.WellTyped K
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  exprLinear : r.ExprsLinear
  exprBackward : r.ExprsBackward
  contentsFree : r.ContentsFree
  contentLegs : ∀ f ∈ r.faces, ∃ tgt, r.exprLegs K f.2.2 = some ([], tgt)
  stretchesKeyed : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count
  facesNodup : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
    ∀ f ∈ r.faces, f.2.1.length = f.1.length
  keysNodup : (r.rtrees.flatMap RTree.keys).Nodup
  wordsNonempty : ∀ p < r.program.length, r.program.word p ≠ []
  formItems : ∀ fm ∈ r.forms, ∃ src tgt, r.exprLegs K fm.node = some ([], tgt) ∧
    r.exprLegs K fm.map = some (src, tgt)
  mapsFree : ∀ fm ∈ r.forms, fm.map ∉ r.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ r.exprs.flatMap ENode.mapRefs → ∃ b, r.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ r.faces, fm.map ≠ f.2.2
  formsNodup : (r.forms.map BVForm.node).Nodup ∧ (r.forms.map BVForm.map).Nodup
  formsInBanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N)
  formsGen : ∀ fm ∈ r.forms,
    K.gen (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f
  exprTyped : r.ExprTyped K
  entriesStart : r.EntriesStart
  itemsOfTrees : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems
  fixedArity : ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | _ => True
  stretchesShaded : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true
  belowSep : r.BelowSep

/-- The invariants of the run give those but the items and letters of the contents. -/
theorem RunInv.toCore {K : RecordKit} {r : Record} (h : RunInv K r) : RunInvCore K r :=
  { backward := h.backward, normal := h.normal, treesBelow := h.treesBelow, fit := h.fit, keyed := h.keyed,
    typed := h.typed, exprsBelow := h.exprsBelow, exprLinear := h.exprLinear, exprBackward := h.exprBackward,
    contentsFree := h.contentsFree,
    contentLegs := fun f hf => by obtain ⟨its, hl, -⟩ := h.contentItems f hf; exact ⟨_, hl⟩,
    stretchesKeyed := h.stretchesKeyed, facesNodup := h.facesNodup, keysNodup := h.keysNodup,
    wordsNonempty := h.wordsNonempty, formItems := h.formItems, mapsFree := h.mapsFree, formsNodup := h.formsNodup,
    formsInBanks := h.formsInBanks, formsGen := h.formsGen, exprTyped := h.exprTyped, entriesStart := h.entriesStart,
    itemsOfTrees := h.itemsOfTrees, fixedArity := h.fixedArity, stretchesShaded := h.stretchesShaded,
    belowSep := h.belowSep }

/-- **The invariants of the run** from those but the contents, and the three facts of the contents. -/
theorem RunInvCore.toRunInv {K : RecordKit} {r : Record} (h : RunInvCore K r) (hcItems : r.ContentItems K)
    (hcLetters : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => (r.itemWord it).map fun a => K.A.dim a.1)
    (hcWord : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) : RunInv K r :=
  { backward := h.backward, normal := h.normal, treesBelow := h.treesBelow, fit := h.fit, keyed := h.keyed,
    typed := h.typed, exprsBelow := h.exprsBelow, exprLinear := h.exprLinear, exprBackward := h.exprBackward,
    contentsFree := h.contentsFree, contentItems := hcItems,
    stretchesKeyed := h.stretchesKeyed, facesNodup := h.facesNodup, keysNodup := h.keysNodup,
    wordsNonempty := h.wordsNonempty, formItems := h.formItems, mapsFree := h.mapsFree, formsNodup := h.formsNodup,
    formsInBanks := h.formsInBanks, formsGen := h.formsGen, exprTyped := h.exprTyped, entriesStart := h.entriesStart,
    itemsOfTrees := h.itemsOfTrees, fixedArity := h.fixedArity, stretchesShaded := h.stretchesShaded,
    contentLetters := hcLetters, belowSep := h.belowSep, contentWord := hcWord }

variable {r r' : Record} {d : ℕ}

/-- **The program after the contraction.** -/
theorem m2Core_program_eq (h : m2Core r d = some r') : r'.program = (r.m2Nf d).2.1.1 := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- **The expressions after the contraction**: the old ones, the chain of cups on the content of the face of `ra`,
and the chain of cups on the map of its form. -/
theorem m2Core_exprs (h : m2Core r d = some r') :
    r'.exprs = r.exprs ++ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length ++
      cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d) (r.exprs.length + (r.m2Pn d).length) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- **The contents of the faces after the contraction**: the face of `ra` has the last cup of the chain on its
content. -/
theorem m2Core_contents (h : m2Core r d = some r') :
    r'.faces.map (fun f => f.2.2) = r.faces.map fun f =>
      if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2 := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  simp only [List.map_map]
  rfl

/-- **The forms after the contraction.** -/
theorem m2Core_forms (h : m2Core r d = some r') :
    r'.forms = if r.m2Pn d = [] then r.forms else
      r.forms.filter (fun fm => fm.node ≠ (r.m2CupFace d).2.2) ++
        [⟨cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length, (r.m2Form d).right, (r.m2Form d).left,
          cupChainTop (r.m2Pn d) (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length)⟩] := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

end SymPlGH.Paper.Section14Record
