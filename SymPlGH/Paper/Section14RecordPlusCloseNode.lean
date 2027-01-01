module

public import SymPlGH.Paper.Section14RecordPlusCloseMain
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# Every node of the expressions has its expansion, with the words of its items

`typed_nodePlus`: a covered node whose items are those of `ENode.legs` has an expansion over the program of the
expansion, from the word of the ports of the items of its source to that of its target, given the expansions of the
earlier nodes with their items.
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
  (hl : Cat.WordsListed ws) (hold : Cat.OldWords ws) (K : RecordKit)

/-- The words of the ports of a list of items. -/
abbrev IW (Cat : PlusCatalogue P) (ws : WordProgram) (l : List Item) : List (Fin P.R.letters) :=
  Cat.pw ws (Cat.ports ws l)

theorem iw_append (l l' : List Item) : Cat.IW ws (l ++ l') = Cat.IW ws l ++ Cat.IW ws l' := by
  simp [IW, ports, pw_append]

theorem iw_nil : Cat.IW ws [] = [] := rfl

theorem iw_node (i : ℕ) (b : Bool) : Cat.IW ws [.node i b] = portW P.X (Cat.plusProgram ws) (Cat.flatAddr ws i, b) := by
  simp [IW, ports, itemPorts, pw]

theorem portWords_leaves (L : Word) (hL : ∀ l ∈ L, l ∈ Cat.letters) :
    (L.map fun l => (Cat.leafAddr ws l, false)).flatMap (portWordAt (Cat.plusProgram ws)) = L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))]
      simp [portWordAt, Cat.word_leafAddr ws l (hL l (List.mem_cons_self ..))]

theorem portWords_ports (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    (Cat.ports ws l).flatMap (portWordAt (Cat.plusProgram ws)) = Cat.flatW (itemsWord ws l) := by
  induction l with
  | nil => rfl
  | cons it l ih =>
      simp only [ports, List.flatMap_cons, List.flatMap_append] at ih ⊢
      rw [ih (fun it' h' => hl it' (List.mem_cons_of_mem _ h'))]
      simp only [itemsWord, List.flatMap_cons, flatW_append]
      congr 1
      cases it with
      | node i b =>
          have hi : i < ws.length := hl _ (List.mem_cons_self ..)
          cases b
          · simp [itemPorts, portWordAt, Cat.word_flatAddr ws i hi, Item.word, flatW]
          · simp [itemPorts, portWordAt, Cat.word_flatAddr ws i hi, Item.word, flatW, Cat.flatMap_wl_dualWord]
      | wire a =>
          simp only [itemPorts, Item.word, flatW, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact portWords_leaves (Cat.wl a) (Cat.wl_listed a)

theorem itemsWord_dualItems (l : List Item) : itemsWord ws (dualItems l) = WordNode.dualWord (itemsWord ws l) := by
  induction l with
  | nil => rfl
  | cons it l ih =>
      have hd : dualItems (it :: l) = dualItems l ++ [it.dual] := by simp [dualItems]
      rw [hd]
      simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
      rw [ih, WordNode.dualWord_append]
      congr 1
      cases it with
      | node i b => cases b <;> simp [Item.dual, Item.word, dualWord_dualWord]
      | wire a => simp [Item.dual, Item.word, WordNode.dualWord]

theorem inProgram_dualItems (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) : ∀ it ∈ dualItems l, it.InProgram ws := by
  intro it hit
  simp only [dualItems, List.mem_map, List.mem_reverse] at hit
  obtain ⟨it', h', rfl⟩ := hit
  cases it' with
  | node i b =>
      have := hl _ h'
      simpa [Item.dual, Item.InProgram] using this
  | wire a => simp [Item.dual, Item.InProgram]

theorem iw_dualItems (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.IW ws (dualItems l) = Cat.pw ws (dualPorts (Cat.ports ws l)) := by
  rw [Cat.pw_dualPorts, portWords_ports l hl, IW, Cat.pw_ports ws _ (inProgram_dualItems l hl),
    itemsWord_dualItems, flatW, flatW, Cat.flatMap_wl_dualWord]

theorem dualPorts_dualPorts (ps : List (ℕ × Bool)) : dualPorts (dualPorts ps) = ps := by
  simp [dualPorts, List.map_reverse, Function.comp_def]

theorem iw_of_words (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.IW ws l = (Cat.flatW (itemsWord ws l)).map P.X.letterOf := Cat.pw_ports ws l hl

mutual
theorem items_nodes (s : Bool) :
    ∀ (t : RTree) (l : List Item), t.items = some l → ∀ it ∈ l, ∃ j b, it = Item.node j b
  | .equality cs, l, h, it, hit => forest_items_nodes s cs l (by simpa [RTree.items] using h) it hit
  | .crossing _ p inv ch, l, h, it, hit => by
      simp only [RTree.items, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      have hm : it = Item.node p true ∨ it = Item.node p false ∨ it ∈ l' := by
        cases inv <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons, List.mem_append,
          List.mem_singleton] at hit <;> tauto
      rcases hm with rfl | rfl | hit
      · exact ⟨p, true, rfl⟩
      · exact ⟨p, false, rfl⟩
      · exact items_nodes s ch l' hl' it hit
  | .readout _ _ p _, l, h, it, hit => by
      simp only [RTree.items, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hit
      exact ⟨p, false, hit⟩
  | .corner _, l, h, _, _ => by simp [RTree.items] at h

theorem forest_items_nodes (s : Bool) :
    ∀ (f : RForest) (l : List Item), f.items = some l → ∀ it ∈ l, ∃ j b, it = Item.node j b
  | .nil, l, h, it, hit => by
      simp only [RForest.items, Option.some.injEq] at h
      subst h; simp at hit
  | .cons t rest, l, h, it, hit => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, l2, h2, rfl⟩ := h
      rcases List.mem_append.mp hit with hit | hit
      · exact items_nodes s t l1 h1 it hit
      · exact forest_items_nodes s rest l2 h2 it hit
end

theorem pw_eq_portsWord (D : List (ℕ × Bool)) : Cat.pw ws D = (Cat.portsWord ws D).map P.X.letterOf := by
  simp only [pw, portsWord, List.map_flatMap]; rfl

theorem portW_leaf {a : Letter} (ha : a ∈ Cat.letters) (b : Bool) :
    portW P.X (Cat.plusProgram ws) (Cat.leafAddr ws a, b) = [P.X.letterOf (a.1, b != a.2)] := by
  cases b <;> simp [portW, portWordAt, Cat.word_leafAddr ws _ ha, WordNode.dualWord, dualLetter]

theorem typed_transB (hcl : Cat.BankClosed) {a : ℕ × Bool} (ha : Cat.PortOK ws a) {M : ℕ} (hbM : Cat.bank M) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.transB ws a M) (Cat.pw ws [a] ++ [P.X.letterOf (M, false)])
      (P.X.letterOf (Cat.trF ws [a] M, false) :: Cat.pw ws [a]) := by
  have hMl := (hcl [] M hbM).2
  have hNl := (hcl [] _ (hcl (portWordAt (Cat.plusProgram ws) a) M hbM).1).2
  have hs : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws a.1 a.2 (M, false) true, false) =
      portWordAt (Cat.plusProgram ws) a ++ [(M, false)] := by
    show (Cat.plusProgram ws).word _ = _
    rw [Cat.word_transAddr ws _ ha.1 a.2 _ hMl true, word_portNode Cat ws a.1 ha.1]; rfl
  have ht : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws a.1 a.2
      (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) false, false) =
      (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) :: portWordAt (Cat.plusProgram ws) a := by
    show (Cat.plusProgram ws).word _ = _
    rw [Cat.word_transAddr ws _ ha.1 a.2 _ hNl false, word_portNode Cat ws a.1 ha.1]; rfl
  have tT := typed_table (X := P.X) (ws := Cat.plusProgram ws) Cat.transLabel
    (Cat.transAddr ws a.1 a.2 (M, false) true, false)
    (Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) false, false)
    (by rw [hs, ht]; exact Cat.trans_some _ M ha.2 hbM)
  rw [hs, ht] at tT
  have tr := typed_tensor (typed_read (X := P.X) (ws := Cat.plusProgram ws)
    (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false)))
    (typed_identity (X := P.X) (ws := Cat.plusProgram ws) a)
  exact typed_congr (typed_comp tT (typed_congr tr (by simp [portW]) rfl)) (by simp [pw, portW])
    (by simp [pw, portW, trF])

theorem typed_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Cat.PortOK ws q) → Cat.bank M →
      CExpr.Typed P.X (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.pw ws D ++ [P.X.letterOf (M, false)])
        (P.X.letterOf (Cat.trF ws D M, false) :: Cat.pw ws D)
  | [], M, _, hM => typed_congr (typed_identity (X := P.X) (ws := Cat.plusProgram ws) _)
      (by rw [portW_leaf (hcl [] M hM).2]; rfl) (by rw [portW_leaf (hcl [] M hM).2]; rfl)
  | [a], M, hD, hM => typed_transB hcl (hD a List.mem_cons_self) hM
  | a :: b :: L, M, hD, hM => by
      have hL : ∀ q ∈ b :: L, Cat.PortOK ws q := fun q hq => hD q (List.mem_cons_of_mem _ hq)
      have t1 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) a)
        (typed_transF hcl (b :: L) M hL hM)
      have t2 := typed_tensor (typed_transB hcl (hD a List.mem_cons_self) (Cat.bank_trF (ws := ws) hcl (b :: L) M hM))
        (typed_idPorts (Cat := Cat) (ws := ws) (b :: L))
      exact typed_congr (typed_comp t1 (typed_congr t2 (by simp [pw]) rfl)) (by simp [pw]) (by simp [pw, trF])

theorem iw_wire (a : Letter) : Cat.IW ws [.wire a] = (Cat.wl a).map P.X.letterOf := by
  rw [iw_of_words _ (by simp [Item.InProgram])]; simp [itemsWord, Item.word, flatW]

theorem portOK_itemPorts (hold : Cat.OldWords ws) (hwo : Cat.WiresOld) (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    ∀ q ∈ Cat.ports ws l, Cat.PortOK ws q := by
  intro q hq
  simp only [ports, List.mem_flatMap] at hq
  obtain ⟨it, hit, hq⟩ := hq
  cases it with
  | node i b =>
      simp only [itemPorts, List.mem_singleton] at hq
      subst hq
      exact portOK_flatAddr hold i (hl _ hit) b
  | wire a =>
      simp only [itemPorts, List.mem_map] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      have hxl := Cat.wl_listed a x hx
      refine ⟨Cat.leafAddr_lt ws x hxl, fun y hy => ?_⟩
      simp [portWordAt, Cat.word_leafAddr ws _ hxl] at hy
      rw [hy]
      exact hwo a x hx

include hl in
theorem typed_sideE (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.PortOK ws q) {ok : Bool}
    {wires tgtWires : List Item} {x : CExpr P.R.signature} {u v : List (Fin P.R.letters)}
    (hx : CExpr.Typed P.X (Cat.plusProgram ws) x u v) (hu : u = Cat.IW ws wires ++ Cat.pw ws D)
    (hv : v = Cat.pw ws D ++ Cat.IW ws tgtWires) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.sideE ws D ok wires tgtWires x) u v := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · subst hu hv
    show CExpr.Typed _ _ _ (Cat.pw ws [] ++ Cat.pw ws D) (Cat.pw ws D ++ Cat.pw ws [])
    rw [pw_nil, List.nil_append, List.append_nil]
    exact typed_idPorts (Cat := Cat) (ws := ws) D
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, hrt, hw⟩ := hc
        set M := Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N with hMdef
        have hNt := hW _ hN
        have hMf := (hcl [] _ hbM).2
        have hMt : (M, true) ∈ Cat.letters := by simpa using Cat.letters_dual _ hMf
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        have t1 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (N, true), false))
          (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) D) (typed_cup1 hl (Cat.leafAddr ws (M, false), false)))
        have t2 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (N, true), false))
          (typed_tensor (typed_transF hcl D M hD hbM)
            (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (M, true), false)))
        have t3 := typed_tensor (typed_cap1 hl (Cat.leafAddr ws (N, false), false))
          (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) D)
            (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (M, true), false)))
        simp only [portW_leaf hNt, portW_leaf hMf, portW_leaf hMt, portW_leaf hNf, hrt] at t1 t2 t3
        refine typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl)))
          ?_ ?_
        · rw [hu, iw_wire, hN]; simp
        · rw [hv, iw_wire, hw]; simp
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · obtain ⟨hb, hw⟩ := hb'
        have hMl := hW _ hM
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M hb)).2
        have hD' : ∀ q ∈ dualPorts D, Cat.PortOK ws q := by
          intro q hq
          simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          exact portOK_flip (hD q' hq')
        have t1 := typed_tensor (typed_cupPorts (Cat := Cat) (ws := ws) hl D)
          (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false))
            (typed_idPorts (Cat := Cat) (ws := ws) D))
        have t2 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) D)
          (typed_tensor (typed_transF hcl (dualPorts D) M hD' hb) (typed_idPorts (Cat := Cat) (ws := ws) D))
        have t3 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) D)
          (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws)
            (Cat.leafAddr ws (Cat.trF ws (dualPorts D) M, false), false)) (typed_capPorts (Cat := Cat) (ws := ws) hl D))
        simp only [portW_leaf hMl, portW_leaf hNl] at t1 t2 t3
        refine typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl)))
          ?_ ?_
        · rw [hu, iw_wire, hM]; simp
        · rw [hv, iw_wire, hw]; simp
      · exact hx
    · exact hx
  · exact hx

include hleg hl hold in
theorem typed_nodePlus (legs : ℕ → Option (List Item × List Item))
    (envL : ℕ → Option (List Item × List Item)) (envProgram : ℕ → Option (CExpr P.R.signature))
    (hlegsEq : ∀ j la, envL j = some la → legs j = some la)
    (hinv : ∀ j la, envL j = some la →
      ∃ c, envProgram j = some c ∧ CExpr.Typed P.X (Cat.plusProgram ws) c (Cat.IW ws la.1) (Cat.IW ws la.2))
    (hin : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) (e : ENode)
    (hcov : Cat.NodeCovered ws K e) (src tgt : List Item) (he : e.legs K ws envL = some (src, tgt))
    (hsrc : ∀ it ∈ src, it.InProgram ws) (htgt : ∀ it ∈ tgt, it.InProgram ws) :
    ∃ c, Cat.nodePlus ws leg K legs envProgram i e = some c ∧
      CExpr.Typed P.X (Cat.plusProgram ws) c (Cat.IW ws src) (Cat.IW ws tgt) := by
  have hin1 : ∀ {j la}, legs j = some la → ∀ it ∈ la.1, it.InProgram ws :=
    fun hj it hit => hin _ _ hj it (List.mem_append_left _ hit)
  have hin2 : ∀ {j la}, legs j = some la → ∀ it ∈ la.2, it.InProgram ws :=
    fun hj it hit => hin _ _ hj it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp (show (Cat.fixed t (legWord ws s) (legWord ws g)).isSome from hcov)
      obtain ⟨hinw, houtw⟩ := Cat.fixed_words t _ _ kk hkk
      obtain ⟨c, hc, ht⟩ := typed_occSelAt leg hleg i 0 kk (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
        (flatW_listed _) (flatW_listed _) hinw houtw
      refine ⟨c, by simp only [nodePlus, hkk]; exact hc, typed_congr ht ?_ ?_⟩
      · rw [iw_of_words _ hsrc]; simp [itemsWord, legWord, List.flatMap_map, Function.comp_def, Item.word]
      · rw [iw_of_words _ htgt]; simp [itemsWord, legWord, List.flatMap_map, Function.comp_def, Item.word]
  | fixedMap t s g =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp (show (Cat.fixed t (legWord ws s) (legWord ws g)).isSome from hcov)
      obtain ⟨hinw, houtw⟩ := Cat.fixed_words t _ _ kk hkk
      obtain ⟨c, hc, ht⟩ := typed_occSelAt leg hleg i 0 kk (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
        (flatW_listed _) (flatW_listed _) hinw houtw
      refine ⟨c, by simp only [nodePlus, hkk]; exact hc, typed_congr ht ?_ ?_⟩
      · rw [iw_of_words _ hsrc]; simp [itemsWord, legWord, List.flatMap_map, Function.comp_def, Item.word]
      · rw [iw_of_words _ htgt]; simp [itemsWord, legWord, List.flatMap_map, Function.comp_def, Item.word]
  | cup p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨_, rfl, typed_congr (typed_cup1 hl (Cat.flatAddr ws p, false)) rfl ?_⟩
      simp [IW, ports, itemPorts, pw]
  | ident p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, rfl, typed_congr (typed_identity _) (iw_node p false).symm (iw_node p false).symm⟩
  | juxt a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨x, hx, y, hy, he⟩ := he
      cases he
      obtain ⟨cx, hcx, tx⟩ := hinv a x hx
      obtain ⟨cy, hcy, ty⟩ := hinv b y hy
      exact ⟨_, by simp [nodePlus, hcx, hcy], typed_congr (typed_tensor tx ty) (iw_append _ _).symm
        (iw_append _ _).symm⟩
  | mtensor a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨x, hx, y, hy, he⟩ := he
      cases he
      obtain ⟨cx, hcx, tx⟩ := hinv a x hx
      obtain ⟨cy, hcy, ty⟩ := hinv b y hy
      exact ⟨_, by simp [nodePlus, hcx, hcy], typed_congr (typed_tensor tx ty) (iw_append _ _).symm
        (iw_append _ _).symm⟩
  | apply m a =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at he
      obtain ⟨x, hx, y, hy, he⟩ := he
      split at he
      · rename_i hw
        cases he
        obtain ⟨cx, hcx, tx⟩ := hinv a x hx
        obtain ⟨cy, hcy, ty⟩ := hinv m y hy
        have hj : Cat.IW ws x.2 = Cat.IW ws y.1 := by
          rw [iw_of_words _ (hin2 (hlegsEq _ _ hx)), iw_of_words _ (hin1 (hlegsEq _ _ hy)), hw]
        exact ⟨_, by simp [nodePlus, hcx, hcy], typed_comp tx (typed_congr ty hj.symm rfl)⟩
      · cases he
  | mcomp a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at he
      obtain ⟨x, hx, y, hy, he⟩ := he
      split at he
      · rename_i hw
        cases he
        obtain ⟨cx, hcx, tx⟩ := hinv a x hx
        obtain ⟨cy, hcy, ty⟩ := hinv b y hy
        have hj : Cat.IW ws x.2 = Cat.IW ws y.1 := by
          rw [iw_of_words _ (hin2 (hlegsEq _ _ hx)), iw_of_words _ (hin1 (hlegsEq _ _ hy)), hw]
        exact ⟨_, by simp [nodePlus, hcx, hcy], typed_comp tx (typed_congr ty hj.symm rfl)⟩
      · cases he
  | scalar _ a =>
      simp only [ENode.legs] at he
      obtain ⟨c, hc, tc⟩ := hinv a _ he
      exact ⟨c, by simpa [nodePlus] using hc, tc⟩
  | placeCup p a n =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨x, hx, cc, hcc, he⟩ := he
      cases he
      obtain ⟨cx, hcx, tx⟩ := hinv a x hx
      have hxl := hlegsEq _ _ hx
      have hsp := splitItems_append n x.2 cc.1 cc.2 hcc
      have t2 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cc.1))
        (typed_tensor (typed_cup1 hl (Cat.flatAddr ws p, false)) (typed_idPorts (Cat := Cat) (ws := ws)
          (Cat.ports ws cc.2)))
      refine ⟨_, by simp [nodePlus, hcx, hxl, hcc], typed_comp tx (typed_congr t2 ?_ ?_)⟩
      · rw [← hsp, iw_append]; simp [IW]
      · simp [iw_append, IW, ports, itemPorts, pw]
  | rotate a n =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at he
      obtain ⟨x, hx, he⟩ := he
      split at he
      · rename_i hx1
        simp only [Option.map_eq_some_iff] at he
        obtain ⟨cc, hcc, he⟩ := he
        cases he
        obtain ⟨cx, hcx, tx⟩ := hinv a x hx
        have hxl := hlegsEq _ _ hx
        have hsp := splitItems_append n x.2 cc.1 cc.2 hcc
        have t1 := typed_cupPorts (Cat := Cat) (ws := ws) hl (dualPorts (Cat.ports ws cc.1))
        rw [dualPorts_dualPorts] at t1
        have tx' : CExpr.Typed P.X (Cat.plusProgram ws) cx [] (Cat.pw ws (Cat.ports ws cc.1) ++ Cat.IW ws cc.2) := by
          refine typed_congr tx ?_ ?_
          · rw [hx1]; rfl
          · rw [← hsp, iw_append]
        have t2 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (dualPorts (Cat.ports ws cc.1)))
          (typed_tensor tx' (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cc.1)))
        have t3 := typed_tensor (typed_capPorts (Cat := Cat) (ws := ws) hl (Cat.ports ws cc.1))
          (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cc.2 ++ Cat.ports ws cc.1))
        refine ⟨_, by simp [nodePlus, hcx, hxl, hcc], typed_congr (typed_comp t1 (typed_comp
          (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp [pw_append]) rfl))) ?_ ?_⟩
        · rw [hx1]; rfl
        · simp [iw_append, IW, ports, pw_append]
      · cases he
  | close a n p =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at he
      obtain ⟨x, hx, cc, hcc, dd, hdd, he⟩ := he
      split at he
      · rename_i hw
        cases he
        obtain ⟨cx, hcx, tx⟩ := hinv a x hx
        have hxl := hlegsEq _ _ hx
        have hp : p < ws.length := hcov
        have hsp := splitItems_append n x.2 cc.1 cc.2 hcc
        have hsp2 := splitItems_append _ cc.2 dd.1 dd.2 hdd
        have hdin : ∀ it ∈ dd.1, it.InProgram ws := fun it hit => hin2 hxl it (by
          rw [← hsp, ← hsp2]; simp [hit])
        have hd1 : Cat.IW ws dd.1 = portW P.X (Cat.plusProgram ws) (Cat.flatAddr ws p, false) ++
            portW P.X (Cat.plusProgram ws) (Cat.flatAddr ws p, true) := by
          rw [iw_of_words _ hdin, hw, portW_flat p hp false, portW_flat p hp true]
          simp [Item.word, flatW, List.flatMap_append, Cat.flatMap_wl_dualWord]
        have t2 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cc.1))
          (typed_tensor (typed_cap1 hl (Cat.flatAddr ws p, true)) (typed_idPorts (Cat := Cat) (ws := ws)
            (Cat.ports ws dd.2)))
        refine ⟨_, by simp [nodePlus, hcx, hxl, hcc, hdd], typed_comp tx (typed_congr t2 ?_ ?_)⟩
        · rw [← hsp, ← hsp2, iw_append, iw_append, hd1]; simp [IW]
        · simp [iw_append, IW]
      · cases he
  | bend a n =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨x, hx, cc, hcc, he⟩ := he
      cases he
      obtain ⟨cx, hcx, tx⟩ := hinv a x hx
      have hxl := hlegsEq _ _ hx
      have hsp := splitItems_append n x.1 cc.1 cc.2 hcc
      have hcin : ∀ it ∈ cc.1, it.InProgram ws := fun it hit => hin1 hxl it (by rw [← hsp]; simp [hit])
      have t1 := typed_tensor (typed_cupPorts (Cat := Cat) (ws := ws) hl (dualPorts (Cat.ports ws cc.1)))
        (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cc.2))
      rw [dualPorts_dualPorts] at t1
      have t2 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (dualPorts (Cat.ports ws cc.1))) tx
      refine ⟨_, by simp [nodePlus, hcx, hxl, hcc], typed_congr (typed_comp t1 (typed_congr t2 ?_ rfl)) ?_ ?_⟩
      · rw [← hsp, iw_append]; simp [IW]
      · simp [IW]
      · rw [iw_append, iw_dualItems _ hcin]
  | rotMap tR tL j k =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at he
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, he⟩ := he
      split at he
      · rename_i hcond
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨eR, heR, tR'⟩ := hinv tR xR hxR
        obtain ⟨eL, heL, tL'⟩ := hinv tL xL hxL
        obtain ⟨eJ, heJ, tJ'⟩ := hinv j xJ hxJ
        have hR := hlegsEq _ _ hxR
        have hL := hlegsEq _ _ hxL
        have hJ := hlegsEq _ _ hxJ
        have sJ := splitItems_append k xJ.2 cJ.1 cJ.2 hcJ
        have sR := splitItems_append _ xR.1 cR.1 cR.2 hcR
        have sL := splitItems_append _ xL.1 cL.1 cL.2 hc_l
        have sLt := splitItems_append k xL.2 cLt.1 cLt.2 hcLt
        have sub : ∀ {l l' L : List Item}, l ++ l' = L → (∀ it ∈ L, it.InProgram ws) →
            (∀ it ∈ l, it.InProgram ws) ∧ ∀ it ∈ l', it.InProgram ws := fun hL' hP =>
          ⟨fun it hit => hP it (hL' ▸ List.mem_append_left _ hit),
            fun it hit => hP it (hL' ▸ List.mem_append_right _ hit)⟩
        obtain ⟨pJ1, pJ2⟩ := sub sJ (hin2 hJ)
        obtain ⟨pR1, -⟩ := sub sR (hin1 hR)
        obtain ⟨pL1, pL2⟩ := sub sL (hin1 hL)
        obtain ⟨-, pLt2⟩ := sub sLt (hin2 hL)
        have fw : ∀ {u v : Word}, u = v → (Cat.flatW u).map P.X.letterOf = (Cat.flatW v).map P.X.letterOf :=
          fun h => by rw [h]
        have E1 : Cat.IW ws cL.2 = Cat.pw ws (dualPorts (Cat.ports ws cJ.1)) := by
          rw [← iw_dualItems _ pJ1, iw_of_words _ pL2, iw_of_words _ (inProgram_dualItems _ pJ1),
            itemsWord_dualItems]
          exact fw h1
        have E2 : Cat.IW ws cR.1 ++ Cat.IW ws xL.2 = Cat.IW ws xR.1 ++ Cat.IW ws cLt.2 := by
          rw [iw_of_words _ pR1, iw_of_words _ (hin2 hL), iw_of_words _ (hin1 hR), iw_of_words _ pLt2,
            ← List.map_append, ← List.map_append, ← Cat.flatW_append, ← Cat.flatW_append]
          exact fw h2
        have E3 : Cat.IW ws xR.2 ++ Cat.IW ws cLt.2 = Cat.pw ws (dualPorts (Cat.ports ws cJ.1)) ++ Cat.IW ws xJ.1 := by
          rw [← iw_dualItems _ pJ1, iw_of_words _ (hin2 hR), iw_of_words _ pLt2,
            iw_of_words _ (inProgram_dualItems _ pJ1), iw_of_words _ (hin1 hJ), itemsWord_dualItems,
            ← List.map_append, ← List.map_append, ← Cat.flatW_append, ← Cat.flatW_append]
          exact fw h3
        have tA := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws (cR.1 ++ cL.1)))
          (typed_cupPorts (Cat := Cat) (ws := ws) hl (dualPorts (Cat.ports ws cJ.1)))
        rw [dualPorts_dualPorts] at tA
        obtain ⟨hcl, hwo⟩ := hcov
        have hDok : ∀ q ∈ dualPorts (Cat.ports ws cJ.1), Cat.PortOK ws q := by
          intro q hq
          simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          exact portOK_flip (portOK_itemPorts hold hwo _ pJ1 q' hq')
        obtain ⟨-, pR2⟩ := sub sR (hin1 hR)
        have sRt := splitItems_append k xR.2 cRt.1 cRt.2 hcRt
        obtain ⟨pRt1, -⟩ := sub sRt (hin2 hR)
        obtain ⟨pLt1, -⟩ := sub sLt (hin2 hL)
        have Ed : ∀ {l : List Item}, (∀ it ∈ l, it.InProgram ws) →
            itemsWord ws l = WordNode.dualWord (itemsWord ws cJ.1) →
            Cat.IW ws l = Cat.pw ws (dualPorts (Cat.ports ws cJ.1)) := by
          intro l hl hw
          rw [← iw_dualItems _ pJ1, iw_of_words _ hl, iw_of_words _ (inProgram_dualItems _ pJ1),
            itemsWord_dualItems]
          exact fw hw
        have sL' := typed_sideE hl hcl hDok (ok := cJ.1.all (itemIsNode ws)) (wires := cL.1) (tgtWires := cLt.2) tL'
          (by rw [show Cat.IW ws xL.1 = Cat.IW ws cL.1 ++ Cat.IW ws cL.2 by rw [← iw_append, sL], E1])
          (by rw [show Cat.IW ws xL.2 = Cat.IW ws cLt.1 ++ Cat.IW ws cLt.2 by rw [← iw_append, sLt], Ed pLt1 h5])
        have sR' := typed_sideE hl hcl hDok (ok := cJ.1.all (itemIsNode ws)) (wires := cR.1) (tgtWires := cRt.2) tR'
          (by rw [show Cat.IW ws xR.1 = Cat.IW ws cR.1 ++ Cat.IW ws cR.2 by rw [← iw_append, sR], Ed pR2 h4])
          (by rw [show Cat.IW ws xR.2 = Cat.IW ws cRt.1 ++ Cat.IW ws cRt.2 by rw [← iw_append, sRt], Ed pRt1 h6])
        have tG := typed_comp (typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cR.1)) sL')
          (typed_congr (typed_tensor sR' (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cLt.2)))
            E2.symm rfl)
        have tB := typed_tensor tG (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cJ.1))
        have tC := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) (dualPorts (Cat.ports ws cJ.1)))
          (typed_tensor tJ' (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cJ.1)))
        have tD := typed_tensor (typed_capPorts (Cat := Cat) (ws := ws) hl (Cat.ports ws cJ.1))
          (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1))
        refine ⟨_, by simp [nodePlus, heR, heL, heJ, hR, hL, hJ, hcJ, hcR, hc_l, hcLt, hcRt],
          typed_congr (typed_comp (typed_congr tA rfl ?_) (typed_comp tB (typed_comp (typed_congr tC ?_ rfl)
            (typed_congr tD ?_ rfl)))) ?_ ?_⟩
        · show _ = Cat.IW ws cR.1 ++ Cat.IW ws xL.1 ++ Cat.IW ws cJ.1
          rw [← sL, iw_append, E1]
          simp [IW, ports, pw_append]
        · rw [← List.append_assoc, ← E3]
        · show _ = Cat.pw ws (dualPorts (Cat.ports ws cJ.1)) ++ (Cat.IW ws xJ.2 ++ Cat.IW ws cJ.1)
          rw [← sJ, iw_append]
          simp [IW, ports, pw_append, List.append_assoc]
        · simp [IW, ports, pw_append]
        · simp [IW, ports, pw_append]
      · cases he
  | transport p w inv =>
      obtain ⟨hp, hcov'⟩ := hcov
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hfp := portOK_flatAddr hold p hp false
      have hfp1 : Cat.flatAddr ws p < Cat.n1 ws := hfp.1
      set Y := Cat.flatW (ws.word p) with hY
      have hYw : (Cat.plusProgram ws).word (Cat.flatAddr ws p) = Y := Cat.word_flatAddr ws p hp
      have hport : ∀ b, portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b) =
          if b then WordNode.dualWord Y else Y := by
        intro b; cases b <;> simp [portWordAt, hYw]
      have hpn : ∀ b, (Cat.plusProgram ws).word (Cat.portNode ws (Cat.flatAddr ws p) b) =
          if b then WordNode.dualWord Y else Y := by
        intro b; cases b
        · simp [portNode, hYw]
        · simp [portNode, Cat.word_dualAddr ws _ hfp1, hYw]
      have hYold : ∀ a ∈ Y, a.1 ∈ Cat.oldNames := hold p hp
      have hpw : ∀ b, portW P.X (Cat.plusProgram ws) (Cat.flatAddr ws p, b) =
          (if b then WordNode.dualWord Y else Y).map P.X.letterOf := fun b => by simp [portW, hport]
      rcases hcov' with ⟨M, nn, hm', hbank, hshape, hnn⟩ | ⟨N, nn, rfl, hincl, hm', hbank, hround, hsrcS, htgtS, hnn⟩
      · have hsrcV : Cat.IW ws (kitItems ws p (!inv) (K.transport (ws.word p) w inv).src) =
            (Cat.flatW (K.transport (ws.word p) w inv).src).map P.X.letterOf := by
          rw [iw_of_words _ hsrc]
          cases inv
          · rw [if_neg (by decide)] at hshape
            rw [hshape.1]; simp [kitItems, itemsWord, Item.word, flatW]
          · rw [if_pos rfl] at hshape
            rw [hshape.1]; simp [kitItems, itemsWord, Item.word, flatW]
        have htgtV : Cat.IW ws (kitItems ws p inv (K.transport (ws.word p) w inv).tgt) =
            (Cat.flatW (K.transport (ws.word p) w inv).tgt).map P.X.letterOf := by
          rw [iw_of_words _ htgt]
          cases inv
          · rw [if_neg (by decide)] at hshape
            rw [hshape.2]; simp [kitItems, itemsWord, Item.word, flatW]
          · rw [if_pos rfl] at hshape
            rw [hshape.2]; simp [kitItems, itemsWord, Item.word, flatW]
        have hM : (M, false) ∈ Cat.letters := Cat.wl_listed (K.wire w) _ (by rw [hm']; simp)
        cases inv
        · rw [if_neg (by decide)] at hshape hnn
          have hN : (Cat.trW Y M, false) ∈ Cat.letters := Cat.wl_listed nn _ (by rw [hnn]; simp)
          have hsrcw : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws (Cat.flatAddr ws p) false (M, false) true,
              false) = Y ++ [(M, false)] := by
            simp [portWordAt, Cat.word_transAddr ws _ hfp1 false _ hM true, hpn]
          have htgtw : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws (Cat.flatAddr ws p) false
              (Cat.trW Y M, false) false, false) = (Cat.trW Y M, false) :: Y := by
            simp [portWordAt, Cat.word_transAddr ws _ hfp1 false _ hN false, hpn]
          have ht := typed_table (X := P.X) (ws := Cat.plusProgram ws) Cat.transLabel
            (Cat.transAddr ws (Cat.flatAddr ws p) false (M, false) true, false)
            (Cat.transAddr ws (Cat.flatAddr ws p) false (Cat.trW Y M, false) false, false)
            (by rw [hsrcw, htgtw]; exact Cat.trans_some Y M hYold hbank)
          rw [hsrcw, htgtw] at ht
          have tr := typed_tensor (typed_read (X := P.X) (ws := Cat.plusProgram ws) (P.X.letterOf (Cat.trW Y M, false)))
            (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false))
          simp only [hpw, Bool.false_eq_true, ite_false] at tr
          refine ⟨_, by simp [nodePlus, hm', hY, hbank], typed_congr (typed_comp ht (typed_congr tr (by simp) rfl))
            ?_ ?_⟩
          · rw [hsrcV, hshape.1]; simp [flatW, hm', hY]
          · rw [htgtV, hshape.2]; simp [flatW, hnn, hY]
        · rw [if_pos rfl] at hshape hnn
          set N : Letter := (Cat.trW (WordNode.dualWord Y) M, false) with hNdef
          have hN : N ∈ Cat.letters := Cat.wl_listed nn _ (by rw [hnn]; simp)
          have hsrcw : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws (Cat.flatAddr ws p) true (M, false) true,
              false) = WordNode.dualWord Y ++ [(M, false)] := by
            simp [portWordAt, Cat.word_transAddr ws _ hfp1 true _ hM true, hpn]
          have htgtw : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws (Cat.flatAddr ws p) true N false,
              false) = N :: WordNode.dualWord Y := by
            simp [portWordAt, Cat.word_transAddr ws _ hfp1 true _ hN false, hpn]
          have hYdold : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ Cat.oldNames := by
            intro a ha
            simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
            obtain ⟨⟨a', o⟩, hm2, rfl⟩ := ha
            exact hYold (a', o) hm2
          have ht := typed_table (X := P.X) (ws := Cat.plusProgram ws) Cat.transLabel
            (Cat.transAddr ws (Cat.flatAddr ws p) true (M, false) true, false)
            (Cat.transAddr ws (Cat.flatAddr ws p) true N false, false)
            (by rw [hsrcw, htgtw]; exact Cat.trans_some _ M hYdold hbank)
          rw [hsrcw, htgtw] at ht
          have hleafM : portW P.X (Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false) =
              [P.X.letterOf (M, false)] := by
            simp [portW, portWordAt, Cat.word_leafAddr ws _ hM]
          have hleafN : portW P.X (Cat.plusProgram ws) (Cat.leafAddr ws N, false) = [P.X.letterOf N] := by
            simp [portW, portWordAt, Cat.word_leafAddr ws _ hN]
          have tr := typed_tensor (typed_read (X := P.X) (ws := Cat.plusProgram ws) (P.X.letterOf N))
            (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, true))
          simp only [hpw, ite_true] at tr
          have ht' := typed_comp ht (typed_congr tr (by simp) rfl)
          have t1 := typed_tensor (typed_cup1 hl (Cat.flatAddr ws p, false))
            (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false))
              (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false)))
          have t2 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false))
            (typed_tensor ht' (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false)))
          have t3 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false))
            (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws N, false))
              (typed_cap1 hl (Cat.flatAddr ws p, false)))
          simp only [hpw, hleafM, hleafN, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at t1 t3
          simp only [hpw, Bool.false_eq_true, ite_false] at t2
          refine ⟨_, by simp [nodePlus, hm', hY, hNdef, hbank], typed_congr (typed_comp t1
            (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl))) ?_ ?_⟩
          · rw [hsrcV, hshape.1]; simp [flatW, hm', hY]
          · rw [htgtV, hshape.2]; simp [flatW, hnn, hY]
      · -- the inverse at a wire of the dual current of a bank: the transport with its current legs bent
        set M := Cat.trW (WordNode.dualWord Y) N with hMdef
        have hNt : (N, true) ∈ Cat.letters := Cat.wl_listed (K.wire w) _ (by rw [hm']; simp)
        have hMt : (M, true) ∈ Cat.letters := Cat.wl_listed nn _ (by rw [hnn]; simp)
        have hNf : (N, false) ∈ Cat.letters := Cat.letters_dual _ hNt
        have hMf : (M, false) ∈ Cat.letters := Cat.letters_dual _ hMt
        have hsrcw : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws (Cat.flatAddr ws p) false (M, false) true,
            false) = Y ++ [(M, false)] := by
          simp [portWordAt, Cat.word_transAddr ws _ hfp1 false _ hMf true, hpn]
        have htgtw : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws (Cat.flatAddr ws p) false
            (N, false) false, false) = (N, false) :: Y := by
          simp [portWordAt, Cat.word_transAddr ws _ hfp1 false _ hNf false, hpn]
        have ht := typed_table (X := P.X) (ws := Cat.plusProgram ws) Cat.transLabel
          (Cat.transAddr ws (Cat.flatAddr ws p) false (M, false) true, false)
          (Cat.transAddr ws (Cat.flatAddr ws p) false (N, false) false, false)
          (by rw [hsrcw, htgtw, ← hround]; exact Cat.trans_some Y M hYold hbank)
        rw [hsrcw, htgtw] at ht
        have hleaf : ∀ a ∈ Cat.letters, portW P.X (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [P.X.letterOf a] :=
          fun a ha => by simp [portW, portWordAt, Cat.word_leafAddr ws _ ha]
        have tr := typed_tensor (typed_read (X := P.X) (ws := Cat.plusProgram ws) (P.X.letterOf (N, false)))
          (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false))
        simp only [hpw, Bool.false_eq_true, ite_false] at tr
        have ht' := typed_comp ht (typed_congr tr (by simp) rfl)
        have t1 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (N, true), false))
          (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false))
            (typed_cup1 hl (Cat.leafAddr ws (M, false), false)))
        have t2 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (N, true), false))
          (typed_tensor ht' (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (M, true), false)))
        have t3 := typed_tensor (typed_cap1 hl (Cat.leafAddr ws (N, false), false))
          (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.flatAddr ws p, false))
            (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.leafAddr ws (M, true), false)))
        have hdl : ∀ a ∈ Cat.letters, portW P.X (Cat.plusProgram ws) (Cat.leafAddr ws a, true) =
            [P.X.letterOf (a.1, !a.2)] := fun a ha => by
          simp [portW, portWordAt, Cat.word_leafAddr ws _ ha, WordNode.dualWord, dualLetter]
        simp only [hpw, hleaf _ hNt, hleaf _ hMf, hleaf _ hMt, hleaf _ hNf, hdl _ hMf, hdl _ hNf, Bool.not_false,
          ite_true, Bool.false_eq_true, ite_false] at t1 t2 t3
        have hsrcI : Cat.IW ws (kitItems ws p (!true) (K.transport (ws.word p) w true).src) =
            P.X.letterOf (N, true) :: Y.map P.X.letterOf := by
          rw [iw_of_words _ hsrc, hsrcS]; simp [kitItems, itemsWord, Item.word, flatW, hm', hY]
        have htgtI : Cat.IW ws (kitItems ws p true (K.transport (ws.word p) w true).tgt) =
            Y.map P.X.letterOf ++ [P.X.letterOf (M, true)] := by
          rw [iw_of_words _ htgt, htgtS]; simp [kitItems, itemsWord, Item.word, flatW, hnn, hY, hMdef]
        refine ⟨_, by simp [nodePlus, hm']; exact ⟨⟨hincl, hbank, hround⟩, rfl, rfl, rfl⟩, typed_congr (typed_comp t1
          (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl))) ?_ ?_⟩
        · rw [hsrcI]; simp
        · rw [htgtI]; simp
  | detached t w =>
      obtain ⟨m, hm, hinc, hone, htwo, htc⟩ := hcov
      simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨l, hl', rfl, rfl⟩ := he
      obtain ⟨ki, hki⟩ := Option.isSome_iff_exists.mp hinc
      obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.mp hone
      obtain ⟨hiin, hiout⟩ := Cat.inclusion_words _ _ ki hki
      obtain ⟨hoin, hoout⟩ := Cat.eqOne_words _ ko hko
      obtain ⟨incl, hincl, ti⟩ := typed_occAt leg hleg i 0 ki (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] (Cat.wl_listed m)
        (by simp [Cat.colourLetter_mem]) hiin (by simp [hiout, colourLetter])
      obtain ⟨one, hone', tone⟩ := typed_occAt leg hleg i 1 ko [] [Cat.colourLetter (Cat.side m) false]
        (by simp) (by simp [Cat.colourLetter_mem]) (by simp [hoin]) (by simp [hoout, colourLetter])
      obtain ⟨l2, tm, hl2, htm, ttm⟩ := typed_treeMap leg hleg hl hold i (Cat.side m) t 2 htc
      obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp htwo
      obtain ⟨htin, htout⟩ := Cat.eqTwo_words _ kt hkt
      obtain ⟨two, htwo', ttwo⟩ := typed_occAt leg hleg i tm.2 kt
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] (by simp [Cat.colourLetter_mem])
        (by simp) (by simp [htin, colourLetter]) (by simp [htout])
      rw [hl'] at hl2
      cases hl2
      have hYok : ∀ q ∈ Cat.ports ws (dualItems l), Cat.PortOK ws q := by
        intro q hq
        simp only [ports, List.mem_flatMap, dualItems, List.mem_map, List.mem_reverse] at hq
        obtain ⟨it, ⟨it', hit, rfl⟩, hq⟩ := hq
        obtain ⟨j, b, rfl⟩ := items_nodes (Cat.side m) t l hl' it' hit
        simp only [Item.dual, itemPorts, List.mem_singleton] at hq
        subst hq
        exact portOK_flatAddr hold j (items_inProgram (Cat := Cat) _ t htc l hl' _ hit) _
      have hcA := Cat.portW_colourPort ws (Cat.side m) false
      have hcD := Cat.portW_colourPort ws (Cat.side m) true
      have hcf : portW P.X (Cat.plusProgram ws) ((Cat.colourPort ws (Cat.side m) false).1,
          !(Cat.colourPort ws (Cat.side m) false).2) = [P.X.letterOf (Cat.colourLetter (Cat.side m) true)] := by
        rw [portW_flip, show portWordAt (Cat.plusProgram ws) (Cat.colourPort ws (Cat.side m) false) =
            [Cat.colourLetter (Cat.side m) false] by
          simp [portWordAt, colourPort, Cat.word_leafAddr ws _ (Cat.colourLetter_mem _ false)]]
        simp [WordNode.dualWord, colourLetter]
      refine ⟨.comp incl
          (.comp (.tensor (.identity (Cat.colourPort ws (Cat.side m) true))
              (.tensor (.comp one tm.1) (.identity (Cat.colourPort ws (Cat.side m) false))))
            (.comp (.tensor (.identity (Cat.colourPort ws (Cat.side m) true))
                (Cat.crossLeft ws (Cat.side m) false (Cat.ports ws (dualItems l))))
              (.tensor two (Cat.idPorts ws (Cat.ports ws (dualItems l)))))), ?_, ?_⟩
      · simp [nodePlus, hm, hki, hko, hkt, hincl, hone', htm, htwo', hl']
      · have t2 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws)
          (Cat.colourPort ws (Cat.side m) true)) (typed_tensor (typed_comp tone ttm)
            (typed_identity (X := P.X) (ws := Cat.plusProgram ws) (Cat.colourPort ws (Cat.side m) false)))
        have t3 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws)
          (Cat.colourPort ws (Cat.side m) true)) (typed_crossLeft hl (Cat.side m) _ hYok)
        have t4 := typed_tensor ttwo (typed_idPorts (Cat := Cat) (ws := ws) (Cat.ports ws (dualItems l)))
        rw [hcD, hcA] at t2
        rw [hcD] at t3
        refine typed_congr (typed_comp ti (typed_comp (typed_congr t2 (by simp) rfl)
          (typed_comp (typed_congr t3 (by simp) rfl) (typed_congr t4 (by simp) rfl)))) ?_ (by simp [IW])
        rw [hm]
        rw [iw_of_words _ (by simp [Item.InProgram])]
        simp [itemsWord, Item.word, flatW]

end PlusCatalogue

end SymPlGH.Paper.Section14Record
