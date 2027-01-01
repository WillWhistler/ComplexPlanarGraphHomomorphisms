module

public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The local tensors and the trees of the expansion have their words

A local tensor of the catalogue with its legs goes from the word of its source to the word of its target
(`typed_occAt`); the tree of a covered detached tree goes from the colour wire of its side to the word of its string
(`typed_treeMap`), and a covered readout leaf from the colour wire to the word of its node (`typed_readoutMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ i j o a, a ∈ Cat.letters →
    CExpr.Typed P.X (Cat.plusProgram ws) (leg i j o a) [P.X.letterOf a] [P.X.letterOf a])
include hleg

theorem typed_occAt (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (hin : P.R.signature.input k = u.map P.X.letterOf) (hout : P.R.signature.output k = v.map P.X.letterOf) :
    ∃ c, Cat.occAt ws leg i j (some k) u v = some c ∧
      CExpr.Typed P.X (Cat.plusProgram ws) c (u.map P.X.letterOf) (v.map P.X.letterOf) :=
  ⟨_, rfl, typed_wrapOcc (leg i j) (hleg i j) k u v hu hv hin hout⟩

theorem typed_occSelAt (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (hin : P.R.signature.input k = u.map P.X.letterOf) (hout : P.R.signature.output k = v.map P.X.letterOf) :
    ∃ c, Cat.occSelAt ws leg i j (some k) u v = some c ∧
      CExpr.Typed P.X (Cat.plusProgram ws) c (u.map P.X.letterOf) (v.map P.X.letterOf) :=
  ⟨_, rfl, typed_wrapOcc (leg i j) (hleg i j) k u v hu hv hin hout⟩

omit hleg in
theorem flatW_listed (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  simp only [flatW, List.mem_flatMap] at ha
  obtain ⟨b, _, hb⟩ := ha
  exact Cat.wl_listed b a hb

omit hleg in
theorem portW_flat (x : ℕ) (hx : x < ws.length) (b : Bool) :
    portW P.X (Cat.plusProgram ws) (Cat.flatAddr ws x, b) =
      (Cat.flatW (Item.word ws (.node x b))).map P.X.letterOf := by
  have := Cat.pw_itemPorts ws (.node x b) hx
  simpa [itemPorts, pw] using this

variable (hl : Cat.WordsListed ws) (hold : Cat.OldWords ws)
include hl hold

theorem typed_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), Cat.ReadoutCovered ws s k d p →
      ∃ c, Cat.readoutMap ws leg i s k d p j = some c ∧
        CExpr.Typed P.X (Cat.plusProgram ws) c [P.X.letterOf (Cat.colourLetter s false)]
          ((Cat.flatW (WordNode.dualWord (ws.word p))).map P.X.letterOf)
  | 0, p, j, hc => by
      obtain ⟨hk, hw⟩ := hc
      obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨hin, hout⟩ := Cat.readout_words s k kk hkk
      obtain ⟨c, hc, ht⟩ := typed_occSelAt leg hleg i j kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))
        (by simp [Cat.colourLetter_mem]) (Cat.wl_listed _) (by simp [hin, colourLetter])
        (by rw [hout])
      refine ⟨c, by simp only [readoutMap, hkk]; exact hc, typed_congr ht rfl ?_⟩
      simp [hw, flatW, WordNode.dualWord]
  | d + 1, p, j, hc => by
      obtain ⟨x, z, hxz, hx, hw, hz⟩ := hc
      obtain ⟨inner, hin, ht⟩ := typed_readoutMap i s k d z j hz
      have hXd := portOK_flatAddr hold x hx true
      have t1 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.colourPort ws s false))
        (typed_cup1 hl (Cat.flatAddr ws x, true))
      have t2 := typed_tensor (typed_crossRight hl s [(Cat.flatAddr ws x, true)] (by simpa using hXd))
        (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws x, false))
      have t3 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws x, true))
        (typed_tensor ht (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws x, false)))
      rw [Cat.portW_colourPort ws s false] at t1
      refine ⟨_, by simp only [readoutMap, hxz, Option.bind_some, hin, Option.map_some],
        typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp [pw]) rfl)
          (typed_congr t3 (by simp [pw]) rfl))) (by simp) ?_⟩
      rw [hw, portW_flat x hx true, portW_flat x hx false]
      simp [Item.word, flatW, List.flatMap_append, Cat.flatMap_wl_dualWord, WordNode.dualWord_append,
        dualWord_dualWord]

mutual
theorem typed_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
      ∃ l c, t.items = some l ∧ Cat.treeMap ws leg i s t j = some c ∧
        CExpr.Typed P.X (Cat.plusProgram ws) c.1 [P.X.letterOf (Cat.colourLetter s false)]
          (Cat.pw ws (Cat.ports ws (dualItems l)))
  | .equality cs, j, hc => by
      simp only [TreeCovered] at hc
      obtain ⟨l, c, hl', hc', ht⟩ := typed_forestMap i s cs j hc
      exact ⟨l, c, by simpa [RTree.items] using hl', by simpa [treeMap] using hc', ht⟩
  | .crossing _ p inv ch, j, hc => by
      simp only [TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      obtain ⟨l, cj, hl', hcj, ht⟩ := typed_treeMap i s ch j hch
      have hP : ∀ b : Bool, Cat.PortOK ws (Cat.flatAddr ws p, b) := fun b => portOK_flatAddr hold p hp b
      have key : ∀ b : Bool, CExpr.Typed P.X (Cat.plusProgram ws)
          (.comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup (Cat.flatAddr ws p, b)))
            (.comp (.tensor (Cat.crossRight ws s false [(Cat.flatAddr ws p, b)]) (.identity (Cat.flatAddr ws p, !b)))
              (.tensor (.identity (Cat.flatAddr ws p, b)) (.tensor cj.1 (.identity (Cat.flatAddr ws p, !b))))))
          [P.X.letterOf (Cat.colourLetter s false)]
          (Cat.pw ws [(Cat.flatAddr ws p, b)] ++ Cat.pw ws (Cat.ports ws (dualItems l)) ++
            Cat.pw ws [(Cat.flatAddr ws p, !b)]) := by
        intro b
        have t1 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.colourPort ws s false))
          (typed_cup1 hl (Cat.flatAddr ws p, b))
        have t2 := typed_tensor (typed_crossRight hl s [(Cat.flatAddr ws p, b)] (by simpa using hP b))
          (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, !b))
        have t3 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, b))
          (typed_tensor ht (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, !b)))
        rw [Cat.portW_colourPort ws s false] at t1
        refine typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp [pw]) rfl)
          (typed_congr t3 (by simp [pw]) rfl))) (by simp) ?_
        simp [pw]
      cases inv
      · refine ⟨Item.node p true :: l ++ [Item.node p false], _, by simp [RTree.items, hl'],
          by simp [treeMap, hcj]; rfl, ?_⟩
        refine typed_congr (key true) rfl ?_
        simp [ports, itemPorts, pw_append, pw, dualItems, Item.dual]
      · refine ⟨Item.node p false :: l ++ [Item.node p true], _, by simp [RTree.items, hl'],
          by simp [treeMap, hcj]; rfl, ?_⟩
        refine typed_congr (key false) rfl ?_
        simp [ports, itemPorts, pw_append, pw, dualItems, Item.dual]
  | .readout _ k p d, j, hc => by
      simp only [TreeCovered] at hc
      obtain ⟨hp, hr⟩ := hc
      obtain ⟨c, hc', ht⟩ := typed_readoutMap leg hleg hl hold i s k d p j hr
      refine ⟨[.node p false], (c, j + d + 1), by simp [RTree.items], by simp [treeMap, hc'], ?_⟩
      refine typed_congr ht rfl ?_
      rw [Cat.pw_ports ws _ (by simpa [dualItems, Item.dual, Item.InProgram] using hp)]
      simp [itemsWord, Item.word, dualItems, Item.dual]
  | .corner _, j, hc => by simp [TreeCovered] at hc

theorem typed_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ), Cat.ForestCovered ws s f →
      ∃ l c, f.items = some l ∧ Cat.forestMap ws leg i s f j = some c ∧
        CExpr.Typed P.X (Cat.plusProgram ws) c.1 [P.X.letterOf (Cat.colourLetter s false)]
          (Cat.pw ws (Cat.ports ws (dualItems l)))
  | .nil, j, hc => by simp [ForestCovered] at hc
  | .cons t .nil, j, hc => by
      simp only [ForestCovered] at hc
      obtain ⟨l, c, hl', hc', ht⟩ := typed_treeMap i s t j hc
      exact ⟨l, c, by simp [RForest.items, hl'], by simpa [forestMap] using hc', ht⟩
  | .cons t (.cons t' rest), j, hc => by
      simp only [ForestCovered] at hc
      obtain ⟨hdup, ht, hr⟩ := hc
      obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hdup
      obtain ⟨hin, hout⟩ := Cat.eqDup_words s kk hkk
      obtain ⟨dup, hd, htd⟩ := typed_occAt leg hleg i j kk [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false] (by simp [Cat.colourLetter_mem])
        (by simp [Cat.colourLetter_mem]) (by simp [hin, colourLetter]) (by simp [hout, colourLetter])
      obtain ⟨l1, c1, hl1, hc1, ht1⟩ := typed_treeMap i s t (j + 1) ht
      obtain ⟨l2, c2, hl2, hc2, ht2⟩ := typed_forestMap i s (.cons t' rest) c1.2 hr
      refine ⟨l1 ++ l2, (.comp dup (.tensor c2.1 c1.1), c2.2), ?_, ?_, ?_⟩
      · simp only [RForest.items] at hl2 ⊢
        simp [hl1, hl2]
      · simp only [forestMap, hkk, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        exact ⟨dup, hd, c1, hc1, c2, hc2, rfl⟩
      · refine typed_congr (typed_comp htd (typed_congr (typed_tensor ht2 ht1) (by simp) rfl)) rfl ?_
        simp [ports, pw_append, dualItems, List.reverse_append]
end

end PlusCatalogue

end SymPlGH.Paper.Section14Record
