module

public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix

/-!
# The words of the expansions at a detached tree (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

Under the hypotheses on the pieces, the expansion of the map of a detached subtree from its root leg, and of the
further subtrees of an equality tensor, runs from the colour of its side to the string of the dual of its items
(`treeMap_expand_words`, `forestMap_expand_words`): the map denotes its tree value (`cden_treeMap`), whose source is
the colour and whose target is the string of the dual items (`treeV_tgt_dual`). The crossing of the colour with the
string of a list of ports from its right runs from the string followed by the colour to the colour followed by the
string (`crossLeft_expand_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ} {wk : ℕ → Word}

/-- The forest value goes to the expansion of the string of the dual items. -/
theorem forestV_tgt_dual (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) (cs : RForest) (v : NVal)
    (l : List Item) (hs : cs.SpellsV Cat ws s) (hv : Cat.forestV dimE ws s cs = some v) (hl : cs.items = some l) :
    v.tgt = Cat.flatW (itemsWord ws (dualItems l)) := by
  rw [treeV_tgt_forest hwl s cs v l hs hv hl, itemsWord_dualItems_t, flatW_dual hwl]

/-- The string of the ports of the dual of items on the program is the expansion of the string of the dual items. -/
theorem portsWord_dualItems (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) (l : List Item)
    (hl : ∀ it ∈ l, it.InProgram ws) :
    (Cat.ports ws (dualItems l)).flatMap (portWordAt (Cat.plusProgram ws)) = Cat.flatW (itemsWord ws (dualItems l)) :=
  pws_ports h hwl (dualItems l) (inProgram_of_mem_dualItems hl)

/-- The words of an expansion denoting a value are the expansions of its source and target. -/
theorem cden_expand_words {pw : WordProgram} {c : CExpr P.R.signature} {N : NVal} (hc : CDen pw c N)
    {u v : List (Fin P.R.letters)} {e : OExpr P.R.signature u v} {ps : List ℕ}
    (he : CExpr.expandVars P.X pw c = some (⟨u, v, e⟩, ps)) :
    u = N.src.map P.X.letterOf ∧ v = N.tgt.map P.X.letterOf := by
  obtain ⟨E, ps', hE, -⟩ := hc
  have h2 := congrArg (Option.map fun x : (Σ a b, OExpr P.R.signature a b) × List ℕ => (x.1.1, x.1.2.1))
    (he.symm.trans hE)
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2

/-- **The words of the expansion of the map of a detached subtree from its root leg**: from the colour of the side to
the string of the dual of its items. -/
theorem treeMap_expand_words (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (hlr : LegsRead Cat ws leg) (hB : Backward ws) (i : ℕ)
    (s : Bool) (t : RTree) (j : ℕ) (φ : CExpr P.R.signature) (j'' : ℕ) (l : List Item)
    {u v : List (Fin P.R.letters)} (e : OExpr P.R.signature u v) (ps : List ℕ)
    (hφ : Cat.treeMap ws leg i s t j = some (φ, j'')) (hl : t.items = some l) (hb : t.NodesBelow ws.length)
    (hsp : RTree.SpellsV Cat ws s t) (he : CExpr.expandVars P.X (Cat.plusProgram ws) φ = some (⟨u, v, e⟩, ps)) :
    u = (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map P.X.letterOf ∧
      v = ((Cat.ports ws (dualItems l)).flatMap (portWordAt (Cat.plusProgram ws))).map P.X.letterOf := by
  obtain ⟨N, hN, hsrc, hden⟩ := cden_treeMap h hlr hB i s t j (φ, j'') hφ hb
  obtain ⟨hu, hv⟩ := cden_expand_words hden he
  refine ⟨by rw [hu, hsrc, word_colourPort], ?_⟩
  rw [hv, treeV_tgt_dual hwl s t N l hsp hN hl,
    portsWord_dualItems h hwl l (RTree.items_inProgram t l hb hl)]

/-- **The words of the expansion of the map of the further subtrees of an equality tensor**: from the colour of the
side to the string of the dual of their items. -/
theorem forestMap_expand_words (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (hlr : LegsRead Cat ws leg) (hB : Backward ws) (i : ℕ)
    (s : Bool) (cs : RForest) (j : ℕ) (φ : CExpr P.R.signature) (j'' : ℕ) (l : List Item)
    {u v : List (Fin P.R.letters)} (e : OExpr P.R.signature u v) (ps : List ℕ)
    (hφ : Cat.forestMap ws leg i s cs j = some (φ, j'')) (hl : cs.items = some l) (hb : cs.NodesBelow ws.length)
    (hsp : RForest.SpellsV Cat ws s cs) (he : CExpr.expandVars P.X (Cat.plusProgram ws) φ = some (⟨u, v, e⟩, ps)) :
    u = (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map P.X.letterOf ∧
      v = ((Cat.ports ws (dualItems l)).flatMap (portWordAt (Cat.plusProgram ws))).map P.X.letterOf := by
  obtain ⟨N, hN, hsrc, hden⟩ := cden_forestMap h hlr hB i s cs j (φ, j'') hφ hb
  obtain ⟨hu, hv⟩ := cden_expand_words hden he
  refine ⟨by rw [hu, hsrc, word_colourPort], ?_⟩
  rw [hv, forestV_tgt_dual hwl s cs N l hsp hN hl,
    portsWord_dualItems h hwl l (RForest.items_inProgram cs l hb hl)]

/-- **The crossing of the colour with the string of a list of ports from its right is typed**: from the string
followed by the colour to the colour followed by the string. -/
theorem crossLeft_expand_typed (h : PieceHyps Cat ws dimE) (s : Bool) (Y : List (ℕ × Bool))
    (hY : ∀ q ∈ Y, Cat.PortOK ws q) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossLeft ws s false Y)
      ((Y.flatMap (portWordAt (Cat.plusProgram ws))).map P.X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map P.X.letterOf)
      ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map P.X.letterOf ++
        (Y.flatMap (portWordAt (Cat.plusProgram ws))).map P.X.letterOf) := by
  obtain ⟨E, ps, hE, -⟩ := cden_crossLeft (dimE := dimE) h s Y hY
  have hs : (Cat.crossLeftV dimE s false (Y.map (portWordAt (Cat.plusProgram ws)))).src.map P.X.letterOf =
      (Y.flatMap (portWordAt (Cat.plusProgram ws))).map P.X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map P.X.letterOf := by
    rw [PlusCatalogue.crossLeftV, crossLeftRevV_src, word_colourPort]
    simp only [List.reverse_reverse, List.map_append]
    congr 1
  have ht : (Cat.crossLeftV dimE s false (Y.map (portWordAt (Cat.plusProgram ws)))).tgt.map P.X.letterOf =
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map P.X.letterOf ++
        (Y.flatMap (portWordAt (Cat.plusProgram ws))).map P.X.letterOf := by
    rw [PlusCatalogue.crossLeftV, crossLeftRevV_tgt, word_colourPort]
    simp only [List.reverse_reverse, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
  revert E
  rw [hs, ht]
  intro E hE
  exact ⟨E, ps, hE⟩

end SymPlGH.Paper.Section14Record
