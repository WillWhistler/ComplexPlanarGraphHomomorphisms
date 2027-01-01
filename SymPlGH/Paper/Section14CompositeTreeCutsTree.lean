module

public import SymPlGH.Paper.Section14CompositeTreeCuts
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# A cup at every requested letter boundary of the front of a detached tree (Section 14.10, Lemma 14.43)

The disc of a detached tree, built for the requested positions `G` of its front, admits a cup at every requested
position that is a letter boundary of the string of the dual items of the tree, read in the words of the program
(`detached_placeAt`): at a crossing, and at a listed readout with absorbed crossings, the string of the wrap is cut
into blocks at the requested positions and their reflections, and every requested letter boundary is the end of a
block (`wrap_placeAt`); at an equality tensor the position falls into one of the further subtrees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ} {vl : Piece P → NVal}

/-! ## The items of a tree are nodes of the program -/

mutual
theorem rtree_items_inProgram : ∀ (t : RTree), t.NodesBelow ws.length → ∀ l, t.items = some l →
    ∀ it ∈ l, it.InProgram ws
  | .equality cs, hb, l, hl => rforest_items_inProgram cs hb l hl
  | .crossing _ p inv c, hb, l, hl => by
      simp only [RTree.items, Option.map_eq_some_iff] at hl
      obtain ⟨lc, hlc, rfl⟩ := hl
      have ih := rtree_items_inProgram c hb.2 lc hlc
      intro it hit
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hit <;>
        rcases hit with (rfl | hit) | rfl <;> first | exact hb.1 | exact ih it hit
  | .readout _ _ p _, hb, l, hl => by
      simp only [RTree.items, Option.some.injEq] at hl
      subst hl
      intro it hit
      simp only [List.mem_singleton] at hit
      subst hit; exact hb
  | .corner _, _, l, hl => by simp [RTree.items] at hl

theorem rforest_items_inProgram : ∀ (cs : RForest), cs.NodesBelow ws.length → ∀ l, cs.items = some l →
    ∀ it ∈ l, it.InProgram ws
  | .nil, _, l, hl => by simp only [RForest.items, Option.some.injEq] at hl; subst hl; simp
  | .cons t rest, hb, l, hl => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
      obtain ⟨lt, hlt, lr, hlr, rfl⟩ := hl
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact rtree_items_inProgram t hb.1 lt hlt it hit
      · exact rforest_items_inProgram rest hb.2 lr hlr it hit
end

theorem dualItems_inProgram' {l : List Item} (hl : ∀ it ∈ l, it.InProgram ws) : ∀ it ∈ dualItems l, it.InProgram ws := by
  intro it hit
  simp only [dualItems, List.mem_map, List.mem_reverse] at hit
  obtain ⟨x, hx, rfl⟩ := hit
  have := hl x hx
  cases x <;> exact this

/-! ## A wrap by blocks -/

theorem flatMap_take_drop_len (rs : List (ℕ × Bool)) (n : ℕ) :
    ((rs.take n).flatMap fun r => oflat Cat ws r.1 r.2).length +
      ((rs.drop n).flatMap fun r => oflat Cat ws r.1 r.2).length =
        (rs.flatMap fun r => oflat Cat ws r.1 r.2).length := by
  conv_rhs => rw [← List.take_append_drop n rs]
  rw [List.flatMap_append, List.length_append]

/-- **A cup can be placed at every requested letter boundary of the front of a wrap by blocks**, given one at every
requested letter boundary of the front of the disc inside. -/
theorem wrap_placeAt {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (hB : Backward ws) (s : Bool) {q : ℕ}
    (hq : q < ws.length) (b : Bool) (D' : Disc Letter (Piece P)) (Wf : Word) (n : ℕ) (G : List ℕ)
    (hn : (Disc.front (plusKinds Cat ws) D').length = n) (hWf : (Cat.flatW Wf).length = n)
    (hin : ∀ g ∈ innerGaps (oflat Cat ws q b).length G, ∀ k, g = (Cat.flatW (Wf.take k)).length →
      Disc.Placeable (plusKinds Cat ws) D' g) :
    ∀ g ∈ G, ∀ k, g = (Cat.flatW ((Item.word ws (.node q b) ++
        (Wf ++ WordNode.dualWord (Item.word ws (.node q b)))).take k)).length →
      Disc.Placeable (plusKinds Cat ws)
        (crossWraps Cat ws s (refsCut Cat ws (q + 1) q b (wrapCuts (oflat Cat ws q b).length n G)) D') g := by
  intro g hg k hk
  have hm : (Cat.flatW (Item.word ws (.node q b))).length = (oflat Cat ws q b).length := (oflat_len q b).symm
  obtain ⟨hsp, hlt⟩ := refsCut_spell hwl hB (q + 1) q b (wrapCuts (oflat Cat ws q b).length n G) hq
  have hB' : ((refsCut Cat ws (q + 1) q b (wrapCuts (oflat Cat ws q b).length n G)).flatMap
      fun r => oflat Cat ws r.1 r.2).length = (oflat Cat ws q b).length := by rw [hsp]
  have hfr := front_crossWraps (Cat := Cat) s hB _ D' hlt
  have hflen : (Disc.front (plusKinds Cat ws) (crossWraps Cat ws s
      (refsCut Cat ws (q + 1) q b (wrapCuts (oflat Cat ws q b).length n G)) D')).length =
      (oflat Cat ws q b).length + n + (oflat Cat ws q b).length := by
    rw [hfr]; simp only [List.length_append, WordNode.dualWord, List.length_map, List.length_reverse] at hB' ⊢
    omega
  rcases cut_append _ _ hk with ⟨h1, k1, hk1⟩ | ⟨h1, k1, hk1⟩
  · rw [hm] at h1
    by_cases g0 : g = 0
    · rw [g0]; exact placeable_zero'' _
    by_cases gm : g = (oflat Cat ws q b).length
    · have := placeable_crossWraps (Cat := Cat) s hB _ D' 0 hlt (Nat.zero_le _) (placeable_zero'' D')
      rw [hB'] at this; simpa [gm] using this
    have hcut : g ∈ wrapCuts (oflat Cat ws q b).length n G :=
      List.mem_append_left _ (List.mem_filter.mpr ⟨hg, by simp only [decide_eq_true_eq]; omega⟩)
    obtain ⟨n0, hn0⟩ := refsCut_cut hwl hB (q + 1) q b _ g hq (by omega) hcut ⟨k1, hk1⟩
    rw [hn0]; exact placeable_crossWraps_take s hB _ D' n0 hlt
  · rw [hm] at h1 hk1
    rcases cut_append _ _ hk1 with ⟨h2, k2, hk2⟩ | ⟨h2, k2, hk2⟩
    · rw [hWf] at h2
      have hin' := hin (g - (oflat Cat ws q b).length)
        (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp only [decide_eq_true_eq]; omega⟩, rfl⟩) k2 hk2
      have := placeable_crossWraps (Cat := Cat) s hB _ D' _ hlt (by omega) hin'
      rw [hB'] at this; convert this using 1; omega
    · rw [hWf] at h2 hk2
      by_cases e0 : g - (oflat Cat ws q b).length - n = 0
      · have := placeable_crossWraps (Cat := Cat) s hB _ D' n hlt (by omega)
          (placeable_end'' (Cat := Cat) (ws := ws) D' (by omega))
        rw [hB'] at this; convert this using 1; omega
      by_cases eM : (oflat Cat ws q b).length ≤ g - (oflat Cat ws q b).length - n
      · exact placeable_end'' _ (by omega)
      have hk2le : k2 ≤ (Item.word ws (.node q b)).length := by
        by_contra hc
        rw [List.take_of_length_le (by simp only [WordNode.dualWord, List.length_map, List.length_reverse]; omega),
          flatW_dualWord_len, hm] at hk2
        omega
      have hd := flatW_take_dual_len (Cat := Cat) _ hk2le
      rw [hm] at hd
      have hcut : (oflat Cat ws q b).length - (g - (oflat Cat ws q b).length - n) ∈
          wrapCuts (oflat Cat ws q b).length n G := by
        refine List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, by omega⟩)
        simp only [decide_eq_true_eq]; omega
      obtain ⟨n0, hn0⟩ := refsCut_cut hwl hB (q + 1) q b _ _ hq (by omega) hcut
        ⟨(Item.word ws (.node q b)).length - k2, by omega⟩
      have := placeable_crossWraps_drop (Cat := Cat) s hB _ D' n0 hlt
      have htd := flatMap_take_drop_len (Cat := Cat) (ws := ws)
        (refsCut Cat ws (q + 1) q b (wrapCuts (oflat Cat ws q b).length n G)) n0
      rw [hB', hn] at this
      rw [hB'] at htd
      convert this using 1; omega

/-! ## Readouts, subtrees and the detached tree -/

section Subtrees

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A cup can be placed at every requested letter boundary of the front of a listed readout.** -/
theorem detRead_placeAt {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      p < ws.length → Cat.ReadSpell ws s k d p → (∀ a ∈ Cat.flatW (ws.word p), ¬ (plusKinds Cat ws).colour a) →
      ReadoutShape ws d p →
      ∀ g ∈ G, ∀ kk, g = (Cat.flatW ((Item.word ws (.node p true)).take kk)).length →
        Disc.Placeable (plusKinds Cat ws) D g
  | 0, p, j, G, D, hD, _, _, _, _, g, _, _, _ => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, -, rfl⟩ := hD
      by_cases g0 : g = 0
      · exact Or.inl g0
      by_cases hge : (Cat.wl (Cat.readoutWire s k)).length ≤ g
      · exact Or.inr (Or.inl (by simpa [readDisc0, Disc.front, Body.front] using hge))
      simp only [readDisc0, Disc.Placeable, Body.Placeable]
      right; right; left
      omega
  | d + 1, p, j, G, D, hD, hp, hsp, hc, hsh, g, hg, kk, hk => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      obtain ⟨x, z, hs, hx, hz, hw, hr⟩ := hsh
      rw [hs] at hxz
      cases hxz
      obtain ⟨hpe, hsp'⟩ := hsp (x, z) hs
      have hcz : ∀ a ∈ Cat.flatW (ws.word z), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by rw [hpe]; simp [ha])
      obtain ⟨-, -, hfr, -⟩ := detRead_ok leg hwl h hl hB hv hvl hPA i s k d z j _ D' hD' hz hsp' hcz
      refine wrap_placeAt hwl hB s hx true D' (Item.word ws (.node z true)) (oflat Cat ws z true).length G
        (by rw [hfr]; simp [oflat]) (oflat_len z true).symm
        (fun g' hg' k' hk' => detRead_placeAt hwl h hl hB hv hvl hPA i s k d z j _ D' hD' hz hsp' hcz hr g' hg' k' hk')
        g hg kk ?_
      rw [hk]
      congr 3
      simp only [Item.word, hw, WordNode.dualWord_append, dualWord_dualWord_v, List.append_assoc]

mutual
/-- **A cup can be placed in the disc of a subtree at every requested letter boundary of its front.** -/
theorem detTree_placeAt {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ), detTree Cat ws leg i s t j G = some (D, j') →
      t.NodesBelow ws.length → RTree.SpellsV Cat ws s t → (∀ o ∈ t.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1) →
      ∀ l, t.items = some l →
      (∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) →
      ∀ g ∈ G, ∀ k, g = (Cat.flatW ((itemsWord ws (dualItems l)).take k)).length →
        Disc.Placeable (plusKinds Cat ws) D g
  | .equality cs, j, G, D, j', hD, hb, hsp, hrs, l, hlt, hc => by
      simp only [detTree] at hD
      exact detForest_placeAt hwl h hl hB hv hvl hPA i s cs j G D j' hD hb hsp hrs l hlt hc
  | .crossing key p inv c, j, G, D, j', hD, hb, hsp, hrs, l, hlt, hc => by
      have hD' := hD
      simp only [detTree, Option.map_eq_some_iff] at hD'
      obtain ⟨dc, hdc, hdd⟩ := hD'
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      have hlt' := hlt
      simp only [RTree.items, Option.map_eq_some_iff] at hlt'
      obtain ⟨lc, hlc, rfl⟩ := hlt'
      have hcc : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems lc)), ¬ (plusKinds Cat ws).colour a := fun a ha => by
        apply hc; split_ifs <;> (rw [dualItems_wrap, pws_ports_wrap]; simp [ha])
      obtain ⟨-, -, hfc, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i s c j _ dc.1 dc.2 hdc hb.2 hsp lc hlc hcc
      have hip := dualItems_inProgram' (rtree_items_inProgram c hb.2 lc hlc)
      have hWc : (Cat.flatW (itemsWord ws (dualItems lc))).length = dualItemsLen Cat ws c.items := by
        rw [hlc, dualItemsLen, Option.map_some, Option.getD_some, pws_ports h hwl _ hip]
      have hn : (Disc.front (plusKinds Cat ws) dc.1).length = dualItemsLen Cat ws c.items := by
        rw [hfc, hlc]; rfl
      have hrs' : ∀ o ∈ c.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1 := fun o ho => hrs o (by
        simpa [RTree.readoutLeaves] using ho)
      have key : ∀ (x y : Item), y.dual = .node p (!inv) → x.dual = .node p inv →
          ∀ g ∈ G, ∀ k, g = (Cat.flatW ((itemsWord ws (dualItems (x :: (lc ++ [y])))).take k)).length →
          Disc.Placeable (plusKinds Cat ws) (crossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv)
            (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)) dc.1) g := by
        intro x y hy hx g hg k hk
        refine wrap_placeAt hwl hB s hb.1 (!inv) dc.1 (itemsWord ws (dualItems lc)) _ G hn hWc
          (fun g' hg' k' hk' => detTree_placeAt hwl h hl hB hv hvl hPA i s c j _ dc.1 dc.2 hdc hb.2 hsp hrs' lc hlc
            hcc g' hg' k' hk') g hg k ?_
        rw [hk]
        have e : dualItems (x :: (lc ++ [y])) = y.dual :: (dualItems lc ++ [x.dual]) := by simp [dualItems]
        rw [e, hy, hx]
        have e2 : Item.word ws (.node p inv) = WordNode.dualWord (Item.word ws (.node p (!inv))) := by
          simpa using item_word_node_dual (ws := ws) p (!inv)
        simp [itemsWord, e2]
      cases inv
      · exact key _ _ rfl rfl
      · exact key _ _ rfl rfl
  | .readout key k p d, j, G, D, j', hD, hb, hsp, hrs, l, hlt, hc => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, -⟩ := hD
      simp only [RTree.items, Option.some.injEq] at hlt
      subst hlt
      have hfl := pws_ports_node (Cat := Cat) (ws := ws) hb true
      simp only [dualItems, List.reverse_singleton, List.map_singleton, Item.dual, Bool.not_false, hfl,
        ↓reduceIte] at hc
      have hsh : ReadoutShape ws d p := hrs (key, k, p, d) (by simp [RTree.readoutLeaves])
      intro g hg kk hk
      refine detRead_placeAt leg hwl h hl hB hv hvl hPA i s k d p j G D' hD' hb hsp (not_colour_of_dual hc) hsh
        g hg kk ?_
      rw [hk]; simp [dualItems, Item.dual, itemsWord]
  | .corner _, j, G, D, j', hD, _, _, _, _, _, _ => by simp [detTree] at hD

/-- **A cup can be placed in the disc of the further subtrees at every requested letter boundary of its front.** -/
theorem detForest_placeAt {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ), detForest Cat ws leg i s cs j G = some (D, j') →
      cs.NodesBelow ws.length → RForest.SpellsV Cat ws s cs → (∀ o ∈ cs.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1) →
      ∀ l, cs.items = some l →
      (∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) →
      ∀ g ∈ G, ∀ k, g = (Cat.flatW ((itemsWord ws (dualItems l)).take k)).length →
        Disc.Placeable (plusKinds Cat ws) D g
  | .nil, j, G, D, j', hD, _, _, _, _, _, _ => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD, hb, hsp, hrs, l, hlt, hc => by
      simp only [detForest] at hD
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlt
      obtain ⟨lt, hlt', l0, hl0, rfl⟩ := hlt
      simp only [Option.some.injEq] at hl0
      subst hl0
      simp only [List.append_nil] at hc ⊢
      exact detTree_placeAt hwl h hl hB hv hvl hPA i s t j G D j' hD hb.1 hsp.1
        (fun o ho => hrs o (by simp [RForest.readoutLeaves, ho])) lt hlt' hc
  | .cons t (.cons t' rest), j, G, D, j', hD, hb, hsp, hrs, l, hlt, hc => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdup, tj, htj, rj, hrj, hDD⟩ := hD
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlt
      obtain ⟨lt, hlt', lr, hlr, rfl⟩ := hlt
      rw [dualItems_append', pws_ports_append] at hc
      have hlr' : (RForest.cons t' rest).items = some lr := by
        simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr
      have hct : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems lt)), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by simp [ha])
      have hcr : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems lr)), ¬ (plusKinds Cat ws).colour a :=
        fun a ha => hc a (by simp [ha])
      have hrt : ∀ o ∈ t.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1 := fun o ho => hrs o (by
        simp only [RForest.readoutLeaves, List.mem_append]; exact Or.inl ho)
      have hrr : ∀ o ∈ (RForest.cons t' rest).readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1 := fun o ho => hrs o (by
        simp only [RForest.readoutLeaves, List.mem_append] at ho ⊢; exact Or.inr ho)
      obtain ⟨-, -, hft, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i s t (j + 1) _ tj.1 tj.2 htj hb.1 hsp.1 lt hlt' hct
      obtain ⟨-, -, hfr, -⟩ := detForest_ok leg hwl h hl hB hv hvl hPA i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2 hsp.2
        lr hlr' hcr
      have hipt := dualItems_inProgram' (rtree_items_inProgram t hb.1 lt hlt')
      have hipr := dualItems_inProgram' (rforest_items_inProgram (.cons t' rest) hb.2 lr hlr')
      have hWr : (Cat.flatW (itemsWord ws (dualItems lr))).length = (Disc.front (plusKinds Cat ws) rj.1).length := by
        rw [hfr, pws_ports h hwl _ hipr]
      have hWt : (Cat.flatW (itemsWord ws (dualItems lt))).length = (Disc.front (plusKinds Cat ws) tj.1).length := by
        rw [hft, pws_ports h hwl _ hipt]
      have hlen : dualItemsLen Cat ws (RForest.cons t' rest).items = (Disc.front (plusKinds Cat ws) rj.1).length := by
        rw [hlr', dualItemsLen, Option.map_some, Option.getD_some, hfr]
      simp only [Prod.mk.injEq] at hDD
      obtain ⟨rfl, -⟩ := hDD
      intro g hg k hk
      rw [dualItems_append'] at hk
      simp only [itemsWord, List.flatMap_append] at hk
      right; right
      rcases cut_append _ _ hk with ⟨h1, k1, hk1⟩ | ⟨h1, k1, hk1⟩
      · rw [show List.flatMap (Item.word ws) (dualItems lr) = itemsWord ws (dualItems lr) from rfl, hWr] at h1
        left
        refine ⟨h1, detForest_placeAt hwl h hl hB hv hvl hPA i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2 hsp.2 hrr
          lr hlr' hcr g hg k1 hk1⟩
      · rw [show List.flatMap (Item.word ws) (dualItems lr) = itemsWord ws (dualItems lr) from rfl, hWr] at h1 hk1
        by_cases e : g = (Disc.front (plusKinds Cat ws) rj.1).length
        · left
          exact ⟨by omega, placeable_end'' _ (by omega)⟩
        · right
          refine ⟨by omega, ?_⟩
          left
          refine ⟨?_, detTree_placeAt hwl h hl hB hv hvl hPA i s t (j + 1) _ tj.1 tj.2 htj hb.1 hsp.1 hrt lt hlt' hct
            _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by rw [hlen]; simp only [decide_eq_true_eq]; omega⟩,
              by rw [hlen]⟩) k1 hk1⟩
          rw [← hWt]
          have := flatW_take_len_le (Cat := Cat) (List.flatMap (Item.word ws) (dualItems lt)) k1
          exact le_trans (by omega) this
end

/-- **A cup can be placed in the disc of a detached tree at every requested letter boundary of its front**
(Section 14.10, 'A cup in a front'): at every requested position that is the length, in letters of the datum, of a
prefix of the string of the dual items of the tree in the words of the program. -/
theorem detached_placeAt {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (h : PieceHyps Cat ws dimE)
    (hl : LegsRead Cat ws leg) (hB : Backward ws)
    (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) {i : ℕ} {m : Letter} {t : RTree}
    {Δ : Disc Letter (Piece P)} {G : List ℕ} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) (hb : t.NodesBelow ws.length)
    (hsp : RTree.SpellsV Cat ws (Cat.side m) t) (hrs : ∀ o ∈ t.readoutLeaves, ReadoutShape ws o.2.2.2 o.2.2.1)
    {l : List Item} (hlt : t.items = some l)
    (hc : ∀ a ∈ Cat.pws ws (Cat.ports ws (dualItems l)), ¬ (plusKinds Cat ws).colour a) :
    ∀ g ∈ G, ∀ k, g = (Cat.flatW ((itemsWord ws (dualItems l)).take k)).length →
      Disc.Placeable (plusKinds Cat ws) Δ g := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  obtain ⟨-, -, hfr, -⟩ := detTree_ok leg hwl h hl hB hv hvl hPA i _ t 2 G dt.1 dt.2 hdt hb hsp l hlt hc
  have hip := dualItems_inProgram' (rtree_items_inProgram t hb l hlt)
  intro g hg k hk
  right; right; left
  refine ⟨?_, detTree_placeAt leg hwl h hl hB hv hvl hPA i _ t 2 G dt.1 dt.2 hdt hb hsp hrs l hlt hc g hg k hk⟩
  rw [hfr, pws_ports h hwl _ hip, hk]
  exact flatW_take_len_le _ _

end Subtrees

end SymPlGH.Paper.Section14Composite
