module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleWidths
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleDetachedAt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14RecordPlusCloseNode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameExpand

/-!
# The box of a closed tree is a state (Lemma 14.40, Lemma 14.22)

The box of a closed tree (`slBoxStep`) is the map of the tree applied to the base vector of its wire. Its expansion is
a state: no source, its places paired as the map of the tree pairs them (`sspec_boxApply`). The items of the map of a
tree read the string of its contour (`RTree.itemsWord_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

mutual
/-- **The items of the map of a tree read the string of its contour.** -/
theorem RTree.itemsWord_items (ws : WordProgram) : ∀ (t : RTree) (l : List Item), t.items = some l →
    itemsWord ws l = itemsString ws t.contour
  | .equality cs, l, h => RForest.itemsWord_items ws cs l h
  | .crossing _ p inv c, l, h => by
    simp only [RTree.items, Option.map_eq_some_iff] at h
    obtain ⟨l', hl', rfl⟩ := h
    have ih := RTree.itemsWord_items ws c l' hl'
    simp only [itemsWord, itemsString] at ih
    cases inv
    · simp [itemsWord, itemsString, RTree.contour, Item.word, crossWord, ih]
    · simp [itemsWord, itemsString, RTree.contour, Item.word, crossWord, ih]
  | .readout _ _ p _, l, h => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    simp [itemsWord, itemsString, RTree.contour, Item.word, crossWord]
  | .corner _, l, h => by simp [RTree.items] at h

theorem RForest.itemsWord_items (ws : WordProgram) : ∀ (cs : RForest) (l : List Item), cs.items = some l →
    itemsWord ws l = itemsString ws cs.contour
  | .nil, l, h => by
    simp only [RForest.items, Option.some.injEq] at h
    subst h; rfl
  | .cons t rest, l, h => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have h1 := RTree.itemsWord_items ws t a ha
    have h2 := RForest.itemsWord_items ws rest b hb
    simp only [itemsWord, itemsString] at h1 h2 ⊢
    simp [RForest.contour, List.flatMap_append, h1, h2]
end

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- The places of the string of the items of a tree on the program are the places of its map. -/
theorem portsLenT_dualItems {t : RTree} {l : List Item} (hl : t.items = some l) (hw : WidthOK Cat R.program t)
    (hin : ∀ it ∈ dualItems l, it.InProgram R.program) :
    mapTreeLen Cat R.program t = portsLenT (Cat.plusProgram R.program) (Cat.ports R.program (dualItems l)) := by
  rw [portsLenT_items _ hin, PlusCatalogue.itemsWord_dualItems (ws := R.program), lamW_dual,
    RTree.itemsWord_items R.program t l hl, ← lamW_mapTreeWord t hw, mapTreeWord_eq, lamW_dual]

theorem ports_lt_n1 {l : List Item} (hin : ∀ it ∈ l, it.InProgram R.program) :
    ∀ q ∈ Cat.ports R.program l, q.1 < Cat.n1 R.program := by
  intro q hq
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hq
  obtain ⟨it, hit, hq⟩ := hq
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hq
    subst hq
    exact flatAddr_lt_n1' (hin _ hit)
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hq
    obtain ⟨l', hl', rfl⟩ := hq
    exact PlusCatalogue.leafAddr_lt_n1 (Cat := Cat) (ws := R.program) l' (Cat.wl_listed a l' hl')

/-- **The box of a closed tree is a state**: the map of the tree applied to the base vector of its wire has no
source, and its places are paired as the map of the tree pairs them. -/
theorem sspec_boxApply (hT : R.WellTyped K) {n tag pw N c : ℕ} {t : RTree} {m0 : Letter}
    (h0 : R.exprs[n]? = some (.fixed tag [] [pw])) (h1 : R.exprs[n + 1]? = some (.detached t N))
    (h2 : R.exprs[n + 2]? = some (.scalar c (n + 1))) (h3 : R.exprs[n + 3]? = some (.apply (n + 2) n))
    (hpw : R.program.word pw = [m0])
    (hx0 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R n = some x)
    (hx1 : ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R (n + 1) = some x)
    (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters) (hok : TreeOK Cat R.program (Cat.side m0) t)
    (hw : WidthOK Cat R.program t) (o : ℕ) :
    ∃ x l, t.items = some l ∧ Record.ExpAt Cat K R (n + 3) x (dualItems l) ∧
      SSpec (Cat.plusProgram R.program) x o (mapTreeLen Cat R.program t) (mapTreePart Cat R.program t) := by
  obtain ⟨hn3, he3⟩ := exprs_get_of_getElem? h3
  obtain ⟨hn1, he1⟩ := exprs_get_of_getElem? h1
  obtain ⟨hn0, he0⟩ := exprs_get_of_getElem? h0
  -- the items of the nodes
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    rw [exprLegs_eq K R n hn0, he0]; rfl
  obtain ⟨src1, tgt1, hlg1, -, -, hin1⟩ := hT (n + 1) hn1
  have hlg1' := hlg1
  rw [exprLegs_eq K R (n + 1) hn1, he1] at hlg1'
  simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hlg1'
  obtain ⟨l, hl, hsrc1, htgt1⟩ := hlg1'
  have hl1 : R.exprLegs K (n + 1) = some ((K.detached t R.program N).src.map Item.wire, dualItems l) := by
    rw [hlg1, hsrc1, htgt1]
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K h2 (by omega)
  rw [hl1] at hl2
  obtain ⟨src3, tgt3, hlg3, -⟩ := hT (n + 3) hn3
  have hlg3' := hlg3
  rw [exprLegs_eq K R (n + 3) hn3, he3] at hlg3'
  simp only [ENode.legs, show n < n + 3 by omega, show n + 2 < n + 3 by omega, ↓reduceIte, hl0, hl2,
    Option.bind_some] at hlg3'
  have hsrc : (K.detached t R.program N).src = [m0] := by
    split at hlg3'
    · next hc =>
      have : itemsWord R.program ((K.detached t R.program N).src.map Item.wire) =
          (K.detached t R.program N).src := by
        generalize (K.detached t R.program N).src = L
        induction L with
        | nil => rfl
        | cons a L ih => simp only [List.map_cons, itemsWord, List.flatMap_cons, Item.word] at ih ⊢; rw [ih]; rfl
      rw [this] at hc
      rw [← hc]; simp [itemsWord, Item.word, hpw]
    · cases hlg3'
  -- the expansions
  obtain ⟨x0, hx0⟩ := hx0
  obtain ⟨x1, hx1⟩ := hx1
  obtain ⟨k, hk, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) h0 hx0
  rw [← hp2] at hx1
  obtain ⟨hl3, hp3⟩ := plusAt_apply_sl Cat K hT h3 (by omega) (by omega) hx0 hx1 hl0 hl2
  refine ⟨_, l, hl, ⟨hp3, hl3⟩, ?_⟩
  rw [hp2] at hx1
  have hinD : ∀ it ∈ dualItems l, it.InProgram R.program := fun it h =>
    hin1 it (List.mem_append_right _ (by rw [← htgt1]; exact h))
  have hfw := Cat.fixed_words tag _ _ k hk
  have hu : ∀ a ∈ Cat.flatW (legWord R.program []), a ∈ Cat.letters := by simp [legWord, PlusCatalogue.flatW]
  have hv : ∀ a ∈ Cat.flatW (legWord R.program [pw]), a ∈ Cat.letters := by
    intro a ha
    simp only [legWord, PlusCatalogue.flatW, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpw] at ha
    exact Cat.wl_listed m0 a ha
  have hvl : (Cat.flatW (legWord R.program [pw])).length = (Cat.wl m0).length := by
    simp [legWord, PlusCatalogue.flatW, hpw]
  obtain ⟨πB, hB1, hB2, hB3, -, hB5⟩ := wrapOcc_ends (Cat := Cat) R.program n 0 k _ _ hu hv
    (by rw [hfw.1]; simp [PlusCatalogue.flatW]) (by rw [hfw.2]; simp [PlusCatalogue.flatW]) o
  refine sspec_apply _ _ o (Cat.wl m0).length _ _ ⟨πB, hB1, by rw [hB2]; simp [legWord, PlusCatalogue.flatW],
    by rw [hB3, hvl], hB5⟩ ?_
  obtain ⟨π, hD1, hD2, hD3, hD4, hD5⟩ := tangle_detachedAt (Cat := Cat) (K := K) h1 hx1 hsrc hcol hok
    (fun l' hl' => by rw [hl] at hl'; cases hl'; exact ports_lt_n1 hinD)
    (fun l' hl' => by rw [hl] at hl'; cases hl'; exact portsLenT_dualItems hl hw hinD) _
  exact ⟨π, hD1, hD2, hD3, hD4, hD5⟩

end SymPlGH.Paper.Section14Record
