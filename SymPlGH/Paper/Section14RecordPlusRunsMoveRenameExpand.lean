module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameNodes

/-!
# The expansion of one old node over an extended program

`PlusCatalogue.ProgExt Cat ws ws'`: the program `ws'` extends the program `ws`, which refers backwards, and the
flattened programs extend accordingly. Then the ports of the items on the old program are renamed (`ports_ren`), the
listed readouts with their absorbed crossings and the trees of the detached trees are renamed
(`readoutMap_ren`, `treeMap_ren`), and so is the expansion of every old node of the expressions (`nodePlus_ren`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **An extended program**: `ws'` is `ws` with further nodes, `ws` refers backwards, and the flattened program of
`ws'` extends that of `ws`. -/
structure ProgExt (ws ws' : WordProgram) : Prop where
  flat : Cat.FlatExt ws ws'
  more : ∃ more, ws' = ws ++ more
  back : Backward ws

variable {ws ws' : WordProgram}

local notation "σ" => Cat.plusRen ws ws'

variable {Cat}

theorem ProgExt.word (h : Cat.ProgExt ws ws') (p : ℕ) (hp : p < ws.length) : ws'.word p = ws.word p := by
  obtain ⟨more, rfl⟩ := h.more; exact WordProgram.word_append ws more hp

theorem ProgExt.lt (h : Cat.ProgExt ws ws') (p : ℕ) (hp : p < ws.length) : p < ws'.length := by
  obtain ⟨more, rfl⟩ := h.more; simp; omega

theorem ProgExt.getD (h : Cat.ProgExt ws ws') (p : ℕ) (hp : p < ws.length) :
    ws'.getD p .empty = ws.getD p .empty := by
  obtain ⟨more, rfl⟩ := h.more; exact List.getD_append _ _ _ _ hp

theorem ProgExt.itemWord (h : Cat.ProgExt ws ws') (it : Item) (hit : it.InProgram ws) : it.word ws' = it.word ws := by
  obtain ⟨more, rfl⟩ := h.more; exact Item.word_append ws more it hit

theorem ProgExt.itemsWord (h : Cat.ProgExt ws ws') (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    itemsWord ws' l = itemsWord ws l := by
  obtain ⟨more, rfl⟩ := h.more; exact itemsWord_append_prog ws more l hl

theorem ProgExt.splitItems (h : Cat.ProgExt ws ws') (n : ℕ) (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    splitItems ws' n l = splitItems ws n l := by
  obtain ⟨more, rfl⟩ := h.more; exact splitItems_append' ws more n l hl

theorem ProgExt.legWord (h : Cat.ProgExt ws ws') (s : List ℕ) (hs : ∀ p ∈ s, p < ws.length) :
    legWord ws' s = legWord ws s := by
  obtain ⟨more, rfl⟩ := h.more; exact legWord_append ws more s hs

theorem lowFlatAddr (p : ℕ) (hp : p < ws.length) : Cat.flatAddr ws p < Cat.n1 ws := by
  have := Cat.flatAddr_lt ws p hp; unfold n1 n0; omega

theorem leafAddr_lt_n1 (a : Letter) (ha : a ∈ Cat.letters) : Cat.leafAddr ws a < Cat.n1 ws := Cat.leafAddr_lt ws a ha

/-! ## Ports of items -/

theorem itemPorts_ren (h : Cat.ProgExt ws ws') (it : Item) (hit : it.InProgram ws) :
    Cat.itemPorts ws' it = (Cat.itemPorts ws it).map (renamePort σ) := by
  cases it with
  | node i b => simp [itemPorts, renamePort, plusRen_flatAddr _ h.flat i hit]
  | wire a =>
      simp only [itemPorts, List.map_map]
      apply List.map_congr_left
      intro l hl
      simp [renamePort, plusRen_leafAddr _ h.flat l (Cat.wl_listed a l hl)]

theorem ports_ren (h : Cat.ProgExt ws ws') (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.ports ws' l = (Cat.ports ws l).map (renamePort σ) := by
  simp only [ports, List.map_flatMap]
  exact List.flatMap_congr fun it hit => itemPorts_ren h it (hl it hit)

theorem ports_low (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) : ∀ p ∈ Cat.ports ws l, p.1 < Cat.n1 ws := by
  intro p hp
  simp only [ports, List.mem_flatMap] at hp
  obtain ⟨it, hit, hp⟩ := hp
  cases it with
  | node i b =>
      simp only [itemPorts, List.mem_singleton] at hp; subst hp
      exact lowFlatAddr i (hl _ hit)
  | wire a =>
      simp only [itemPorts, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact leafAddr_lt_n1 x (Cat.wl_listed a x hx)

theorem dualPorts_low (ps : List (ℕ × Bool)) (hp : ∀ p ∈ ps, p.1 < Cat.n1 ws) :
    ∀ p ∈ dualPorts ps, p.1 < Cat.n1 ws := by
  intro p hq
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  exact hp y hy

/-! ## Listed readouts and trees -/

theorem readoutSplit_ext (h : Cat.ProgExt ws ws') (p : ℕ) (hp : p < ws.length) :
    readoutSplit ws' p = readoutSplit ws p := by
  unfold readoutSplit
  rw [h.getD p hp]
  have hb := h.back p hp
  rw [List.getD_eq_getElem _ _ hp]
  generalize ws[p] = n at hb ⊢
  cases n with
  | cat l x => simp only at hb ⊢; rw [h.getD l (by omega)]
  | _ => rfl

theorem readoutSplit_kids_lt (h : Backward ws) (p : ℕ) (hp : p < ws.length) {x z : ℕ}
    (hs : readoutSplit ws p = some (x, z)) : x < p ∧ z < p := by
  unfold readoutSplit at hs
  have hb := h p hp
  rw [List.getD_eq_getElem _ _ hp] at hs
  generalize ws[p] = n at hb hs
  cases n with
  | cat l x' =>
      simp only at hb hs
      have hl : l < ws.length := by omega
      have hb' := h l hl
      rw [List.getD_eq_getElem _ _ hl] at hs
      generalize ws[l] = m at hb' hs
      cases m with
      | cat a z' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hs hb'
          obtain ⟨rfl, rfl⟩ := hs
          omega
      | _ => simp at hs
  | _ => simp at hs

variable {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem readoutMap_ren (h : Cat.ProgExt ws ws') (hL : Cat.LegRen ws ws' leg leg') (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), p < ws.length →
      Cat.readoutMap ws' leg' i s k d p j = (Cat.readoutMap ws leg i s k d p j).map (renameP σ)
  | 0, p, j, _ => by
      simp only [readoutMap, occSelAt]
      exact occAt_ren Cat h.flat hL i j _ _ _ (colour_letters Cat s false) (wl_letters Cat _)
  | d + 1, p, j, hp => by
      simp only [readoutMap]
      rw [readoutSplit_ext h p hp]
      cases hs : readoutSplit ws p with
      | none => rfl
      | some xz =>
          obtain ⟨x, z⟩ := xz
          obtain ⟨hx, hz⟩ := readoutSplit_kids_lt h.back p hp hs
          simp only [Option.bind_some]
          rw [readoutMap_ren h hL i s k d z j (by omega)]
          cases readoutMap Cat ws leg i s k d z j with
          | none => rfl
          | some inner =>
              have hX : Cat.flatAddr ws' x = σ (Cat.flatAddr ws x) := (plusRen_flatAddr _ h.flat x (by omega)).symm
              have hXl : (Cat.flatAddr ws x, false).1 < Cat.n1 ws := lowFlatAddr x (by omega)
              have e := crossRight_ren Cat h.flat s false [(Cat.flatAddr ws x, true)] (by simpa using hXl)
              simp only [List.map_cons, List.map_nil, renamePort] at e
              simp only [Option.map_some, renameP, hX, colourPort_ren Cat h.flat, renamePort, e]

mutual
theorem treeMap_ren (h : Cat.ProgExt ws ws') (hL : Cat.LegRen ws ws' leg leg') (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), t.NodesBelow ws.length →
      Cat.treeMap ws' leg' i s t j = (Cat.treeMap ws leg i s t j).map fun cj => (renameP σ cj.1, cj.2)
  | .equality cs, j, hb => by simp only [treeMap]; exact forestMap_ren h hL i s cs j hb
  | .crossing _ p inv c, j, hb => by
      simp only [treeMap]
      rw [treeMap_ren h hL i s c j hb.2]
      cases treeMap Cat ws leg i s c j with
      | none => rfl
      | some cj =>
          have hX : Cat.flatAddr ws' p = σ (Cat.flatAddr ws p) := (plusRen_flatAddr _ h.flat p hb.1).symm
          have hXl : (Cat.flatAddr ws p, false).1 < Cat.n1 ws := lowFlatAddr p hb.1
          have e1 := crossRight_ren Cat h.flat s false [(Cat.flatAddr ws p, false)] (by simpa using hXl)
          have e2 := crossRight_ren Cat h.flat s false [(Cat.flatAddr ws p, true)] (by simpa using hXl)
          simp only [List.map_cons, List.map_nil, renamePort] at e1 e2
          cases inv <;> simp only [Option.map_some, renameP, hX, colourPort_ren Cat h.flat, renamePort, e1, e2,
            Bool.false_eq_true, if_false, if_true]
  | .readout _ k p d, j, hb => by
      simp only [treeMap]
      rw [readoutMap_ren h hL i s k d p j hb]
      cases readoutMap Cat ws leg i s k d p j <;> rfl
  | .corner _, _, _ => rfl

theorem forestMap_ren (h : Cat.ProgExt ws ws') (hL : Cat.LegRen ws ws' leg leg') (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), cs.NodesBelow ws.length →
      Cat.forestMap ws' leg' i s cs j = (Cat.forestMap ws leg i s cs j).map fun cj => (renameP σ cj.1, cj.2)
  | .nil, _, _ => rfl
  | .cons t .nil, j, hb => by simp only [forestMap]; exact treeMap_ren h hL i s t j hb.1
  | .cons t (.cons t' rest), j, hb => by
      simp only [forestMap]
      rw [occAt_ren Cat h.flat hL i j _ _ _ (colour_letters Cat s false) (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem s false)]
      cases occAt Cat ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] with
      | none => rfl
      | some dup =>
          simp only [Option.map_some, Option.bind_some]
          rw [treeMap_ren h hL i s t (j + 1) hb.1]
          cases treeMap Cat ws leg i s t (j + 1) with
          | none => rfl
          | some tj =>
              simp only [Option.map_some, Option.bind_some]
              rw [forestMap_ren h hL i s (.cons t' rest) tj.2 hb.2]
              cases forestMap Cat ws leg i s (.cons t' rest) tj.2 with
              | none => rfl
              | some rj => rfl
end

mutual
theorem treeItems_inProgram : ∀ (t : RTree) (l : List Item), t.NodesBelow ws.length → t.items = some l →
    ∀ it ∈ l, it.InProgram ws
  | .equality cs, l, hb, hl => forestItems_inProgram cs l hb hl
  | .crossing _ p inv c, l, hb, hl => by
      simp only [RTree.items, Option.map_eq_some_iff] at hl
      obtain ⟨l₀, h₀, rfl⟩ := hl
      have ih := treeItems_inProgram c l₀ hb.2 h₀
      intro it hit
      have hor : it = Item.node p true ∨ it = Item.node p false ∨ it ∈ l₀ := by
        cases inv <;> simp at hit <;> tauto
      rcases hor with rfl | rfl | hit
      · exact hb.1
      · exact hb.1
      · exact ih it hit
  | .readout _ _ p _, l, hb, hl => by
      simp only [RTree.items, Option.some.injEq] at hl
      subst hl
      intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact hb
  | .corner _, _, _, hl => by simp [RTree.items] at hl

theorem forestItems_inProgram : ∀ (cs : RForest) (l : List Item), cs.NodesBelow ws.length → cs.items = some l →
    ∀ it ∈ l, it.InProgram ws
  | .nil, l, _, hl => by simp only [RForest.items, Option.some.injEq] at hl; subst hl; simp
  | .cons t rest, l, hb, hl => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
      obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := hl
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact treeItems_inProgram t l₁ hb.1 h₁ it hit
      · exact forestItems_inProgram rest l₂ hb.2 h₂ it hit
end

end PlusCatalogue

end SymPlGH.Paper.Section14Record
