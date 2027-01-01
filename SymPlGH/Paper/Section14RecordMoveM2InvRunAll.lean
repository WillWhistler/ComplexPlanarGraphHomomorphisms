module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunBelowSep
public import SymPlGH.Paper.Section14RecordMoveM2InvRunStart
public import SymPlGH.Paper.Section14RecordMoveM2InvRunFormsSound

/-!
# The invariants of the run after the contraction, assembled (Lemma 14.8 on records, proof of Lemma 14.23)

`m2Core_runInvCore`: the record after the contraction with its cups keeps the invariants of the run but the contents
(`RunInvCore`), from those before it, the facts of
the graph at the contraction (the face of `ra`, the form of its content, the trees of the vertices of `ra`,
`R (L z)` and `z`, which are three distinct entries and none of the other vertex trees, `R` an involution, `R z ≠ L z`),
the cut of the content at the letter of the cups, the kit laws used (`K.DetachedLocal`, the passages, the generated
maps), the letters of the program, and the two fields on items (`hkeyed`, `hitems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The invariants of the run but the contents after the contraction with its cups.** -/
theorem m2Core_runInvCore {Kt : OpenKit} {letters : List ℕ} (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hFS : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hon : ∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p))
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)
    (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true)
    (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)
    (hz : r.treeAt (r.m2z d) ∈ r.vertexTrees)
    (hdist : r.treeAt (r.m2z d) ≠ r.treeAt (r.m2Ra d) ∧
      r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))))
    (hxx : r.treeAt (r.m2Ra d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))))
    (hrest : ∀ v ∈ r.m2Rest d, v ≠ r.treeAt (r.m2Ra d) ∧ v ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∧
      v ≠ r.treeAt (r.m2z d))
    (hbc : r.graph.R (r.m2z d) ≠ r.graph.L (r.m2z d))
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hzc : r.m2z d < r.graph.count) (hLz : r.graph.L (r.m2z d) < r.graph.count) (hra : r.m2Ra d < r.graph.count)
    (hkeyed : r'.ItemsKeyed) (hitems : ∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems)
    : RunInvCore K r' := by
  have hne := m2Core_wordsNonempty hI h hx hx' Kt
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hon' : ∀ p ∈ r.m2Pn d, MagicBlocks.OnWord letters (r'.program.word p) :=
    fun p hp => hon p (m2Pn_below hI h p hp)
  have hfi := m2Core_formItems hI h hface hform hcut hK hne
  have hFS' := m2Core_formsSound hI h hface hform hcut hdim PL hK hFS hon'
  exact
    { backward := m2Core_backward hI h hx hx' Kt
      normal := m2Core_treesNormal hI h hx hx' Kt
      treesBelow := m2Core_treesBelow hI h hx hx' Kt
      fit := m2Core_fit hI h hx hx' Kt
      keyed := hkeyed
      typed := m2Core_wellTyped hI h hface hform hcut hK hne
      exprsBelow := m2Core_exprsBelow hI h
      exprLinear := m2Core_exprsLinear hI h hface hform
      exprBackward := m2Core_exprsBackward hI h hface hform
      contentsFree := m2Core_contentsFree hI h hface hform
      contentLegs := fun f hf => by
        obtain ⟨fm, hfm, e⟩ := hFS'.2 f hf
        obtain ⟨_, tgt, h1, -⟩ := hfi fm hfm
        exact ⟨tgt, e ▸ h1⟩
      stretchesKeyed := m2Core_stretchesKeyed h
      facesNodup := m2Core_facesNodup h hI
      keysNodup := m2Core_keysNodup hI h hdist hxx hz hrest hbc
      wordsNonempty := hne
      formItems := hfi
      mapsFree := m2Core_mapsFree hI h hface hform
      formsNodup := ⟨m2Core_formsNodup_nodes hI h hface hform, m2Core_formsNodup_maps hI h hface hform⟩
      formsInBanks := m2Core_formsInBanks hI h hform
      formsGen := m2Core_formsGen hI h hface hform hcut hdim PL hK hFS hon' MC
      exprTyped := m2Core_exprTyped hI h hO
      entriesStart := m2Core_entriesStart hI h hRR hzc hLz hra hdist
      itemsOfTrees := hitems
      fixedArity := m2Core_fixedArity hI h
      stretchesShaded := m2Core_stretchesShaded h
      belowSep := m2Core_belowSep hI h hface hform }

end SymPlGH.Paper.Section14Record
