module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedBlockCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivMoved
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStretch
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStringOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPieceCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# The runs of the shaded doubled leaf: the unrotated face `W` after the box in the final digon (proof of Lemma 14.23)

When `W` is not rotated, its content is its old content, and the face `W` after the box is covered through the face
`W` after the rotations (`slRotStage_holds`), which reads the same content: its reading `S_u B S_h` splits into blocks,
one for each entry of `V`: an item of the tree of the leaf or of a tree of the right side alone, at an entry of its
contour; the items of a tree of the left side, at the entry of the string of the tree. An occurrence at an item of a
block is one in the port of its entry (`SlotsTo`): for one item its own port, for a tree of the left side the written
string, by the occurrences in its pieces (`StrInv.occ_Y`). And an occurrence in the port of an entry of `V` is one at the
far side of its fresh crossing, by the node of the dual string of the entry (`Record.slBoxRec_far_sideOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

variable (Cat) in
/-- **A block of a reading taken in by an entry** (a node with a passage): an occurrence of an old node at an item of
the block is one in the port of the entry, moved by the letters before the item; and the block has the letters of
the entry. -/
def SlotsTo (s : Record) (n₀ : ℕ) (B : List RItem) (v : ℕ × Bool) : Prop :=
  (∀ i (hi : i < B.length) q sd, q < n₀ → Record.SideOcc Cat s q (B[i]).key (B[i]).sideCode sd →
    (blockOff (Record.itemLen Cat s) B i + sd.1, sd.2) ∈
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program v.1, v.2)) ∧
  (B.map fun it => Record.itemLen Cat s it.node).sum = (Cat.flatW (crossWord s.program v.1 v.2)).length

theorem flatW_dual_length_sl (w : Word) : (Cat.flatW (WordNode.dualWord w)).length = (Cat.flatW w).length := by
  unfold PlusCatalogue.flatW; rw [Cat.flatMap_wl_dualWord]; simp [WordNode.dualWord]

theorem flatW_crossWord_length_sl (ws : WordProgram) (p : ℕ) (b : Bool) :
    (Cat.flatW (crossWord ws p b)).length = (Cat.flatW (ws.word p)).length := by
  unfold crossWord; split
  · exact flatW_dual_length_sl _
  · rfl

/-- **The items of a tree of a record with distinct keys, one by one, are taken in by the entries of its contour.** -/
theorem slotsTo_tree {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {U : RTree} (hU : U ∈ s.rtrees)
    (n₀ : ℕ) : List.Forall₂ (SlotsTo Cat s n₀) (U.ritems.map fun it => [it]) U.contour := by
  rw [← RTree.zitems_fst, ← RTree.zitems_snd, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun z hz => ?_
  have hndU : U.keys.Nodup := (List.nodup_flatMap.mp hnd).1 _ hU
  obtain ⟨hnode, -⟩ := RTree.zitems_inv U hndU z hz
  have hsd := Record.sideDual_zitems hnd hU hz
  have hzr : z.1 ∈ U.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hz
  obtain ⟨k₁, k₂⟩ := RTree.ritems_kn U z.1 hzr
  have htree : (z.1.key, z.1.node) ∈ Record.crossingItems s ∨ ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems s := by
    cases hs : z.1.side with
    | none => obtain ⟨e, he⟩ := k₂ hs; exact .inr ⟨e, List.mem_flatMap.mpr ⟨U, hU, he⟩⟩
    | some b => exact .inl (List.mem_flatMap.mpr ⟨U, hU, k₁ b hs⟩)
  refine ⟨fun i hi q sd _ hs => ?_, ?_⟩
  · have hi0 : i = 0 := by simpa using hi
    subst hi0
    obtain ⟨-, p', h2, hk⟩ := hs
    have hp' : p' = z.1.node := key_node_unique_trees hnd h2 htree
    simp only [Function.comp_apply, List.getElem_cons_zero, blockOff, List.take_zero, List.map_nil, List.sum_nil,
      Nat.zero_add] at hk h2 ⊢
    rw [hp', hsd, hnode] at hk
    exact hk
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Function.comp_def]
    rw [flatW_crossWord_length_sl, ← hnode]; rfl

/-- **The items of a tree of a record with distinct keys are taken in by the entry of the written string of its
contour**, read forwards, in a program extending the string, when the old nodes come before the string. -/
theorem slotsTo_string (hF : Cat.FlatCat) {s : Record} (hBs : Backward s.program)
    (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {U : RTree} (hU : U ∈ s.rtrees) {ws₀ : WordProgram}
    (hB₀ : Backward ws₀) (hlb : ∀ x ∈ U.contour, x.1 < ws₀.length) {n₀ : ℕ} (hn₀ : n₀ ≤ ws₀.length)
    (hext : ∃ more, s.program = (pushAll ws₀ U.contour).2 ++ more) {Y : ℕ} (hY : (pushAll ws₀ U.contour).1 = some Y) :
    SlotsTo Cat s n₀ U.ritems (Y, false) := by
  have hndU : U.keys.Nodup := (List.nodup_flatMap.mp hnd).1 _ hU
  obtain ⟨C, off, I⟩ := pushAll_strInv (Cat := Cat) hF hBs hB₀ U.contour hlb hext Y hY
  obtain ⟨hpl, hspec⟩ := pushAllPieces_spec hB₀ U.contour hlb
  obtain ⟨⟨mw, hmw⟩, -, -, -, -⟩ := pushAll_spec hB₀ U.contour hlb
  obtain ⟨more, hmore⟩ := hext
  set Dn := pushAllPieces ws₀ U.contour with hDn
  set c := U.contour with hc
  have hlenR : U.ritems.length = c.length := RTree.ritems_length_contour U
  have hwsl : ws₀.length ≤ s.program.length := by rw [hmore, hmw]; simp
  -- the pieces against the entries
  have hpiece : ∀ k (hk : k < c.length), PieceOf s.program (Dn.getD k 0) (c.getD k (0, false)).1
      (c.getD k (0, false)).2 ∧ (c.getD k (0, false)).1 < ws₀.length ∧ Dn.getD k 0 < (pushAll ws₀ c).2.length ∧
      ((c.getD k (0, false)).2 = true → ws₀.length ≤ Dn.getD k 0) := by
    intro k hk
    obtain ⟨hfalse, htrue, hlt, -⟩ := hspec k hk
    have hx : (c.getD k (0, false)).1 < ws₀.length := hlb _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
    refine ⟨?_, hx, hlt, fun hb => (htrue hb).1⟩
    cases hb : (c.getD k (0, false)).2
    · exact .inl ⟨hfalse hb, rfl⟩
    · obtain ⟨hge, hlt', hd⟩ := htrue hb
      refine .inr ⟨by omega, by rw [hmore, List.length_append]; omega, ?_, rfl⟩
      rw [hmore, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt', ← List.getD_eq_getElem?_getD]
      exact hd
  have hzk : ∀ k (hk : k < U.zitems.length), (U.zitems[k]).2 = c.getD k (0, false) ∧
      (U.zitems[k]).1 = U.ritems.getD k ⟨0, none, 0⟩ := by
    intro k hk
    have e₂ := RTree.zitems_snd U
    have e₁ := RTree.zitems_fst U
    constructor
    · rw [hc, ← e₂, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    · rw [← e₁, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  have hzl : U.zitems.length = c.length := by rw [hc, ← RTree.zitems_snd U, List.length_map]
  -- the letters of the pieces
  have hplen : ∀ k (hk : k < c.length), Cat.plen s.program (Cat.flatAddr s.program (Dn.getD k 0), false) =
      Record.itemLen Cat s (U.ritems.getD k ⟨0, none, 0⟩).node := by
    intro k hk
    obtain ⟨hpx, hx, -, h4⟩ := hpiece k hk
    have hxs : (c.getD k (0, false)).1 < s.program.length := by omega
    have := (piece_port (Cat := Cat) hF hBs hpx hxs hxs (fun hb => by have := h4 hb; omega)).2
    rw [this, ← itemLen_eq_qLen (Cat := Cat) (r := s) hxs]
    have hk' : k < U.zitems.length := by omega
    obtain ⟨hnode, -⟩ := RTree.zitems_inv U hndU _ (List.getElem_mem hk')
    rw [(hzk k hk').1, (hzk k hk').2] at hnode
    rw [hnode]
  have hsum : ∀ i, i ≤ c.length → Cat.pLen s.program (piecePorts Cat s.program (Dn.take i)) =
      blockOff (Record.itemLen Cat s) U.ritems i := by
    intro i hi
    unfold PlusCatalogue.pLen piecePorts blockOff
    rw [List.map_map]
    congr 1
    refine List.ext_getElem (by simp [hpl, hlenR]) fun k h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_take, Function.comp_apply]
    have hk : k < c.length := by simp at h₁; omega
    have := hplen k hk
    rw [List.getD_eq_getElem _ _ (by rw [hpl]; exact hk), List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  refine ⟨fun i hi q sd hq hs => ?_, ?_⟩
  · have hi' : i < U.zitems.length := by omega
    have hic : i < c.length := by omega
    set z := U.zitems[i] with hz
    have hzm : z ∈ U.zitems := List.getElem_mem hi'
    have hz1 : U.ritems[i] = z.1 := by
      rw [(hzk i hi').2, List.getD_eq_getElem _ _ hi]
    obtain ⟨hnode, -⟩ := RTree.zitems_inv U hndU z hzm
    have hsd := Record.sideDual_zitems hnd hU hzm
    have hzr : z.1 ∈ U.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzm
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn U z.1 hzr
    have htree : (z.1.key, z.1.node) ∈ Record.crossingItems s ∨
        ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems s := by
      cases hsz : z.1.side with
      | none => obtain ⟨e, he⟩ := k₂ hsz; exact .inr ⟨e, List.mem_flatMap.mpr ⟨U, hU, he⟩⟩
      | some b => exact .inl (List.mem_flatMap.mpr ⟨U, hU, k₁ b hsz⟩)
    rw [hz1] at hs
    obtain ⟨-, p', h2, hk⟩ := hs
    have hp' : p' = z.1.node := key_node_unique_trees hnd h2 htree
    rw [hp', hsd, hnode] at hk
    obtain ⟨hpx, hx, -, h4⟩ := hpiece i hic
    have hzc := (hzk i hi').1
    rw [hzc] at hk
    have hqs : q < s.program.length := by omega
    have hpp := (piece_port (Cat := Cat) hF hBs hpx (by omega) hqs (fun hb => by have := h4 hb; omega)).1
    rw [← hpp] at hk
    have hW : piecePorts Cat s.program Dn = piecePorts Cat s.program (Dn.take i) ++
        (Cat.flatAddr s.program (Dn.getD i 0), false) :: piecePorts Cat s.program (Dn.drop (i + 1)) := by
      have hiD : i < Dn.length := by rw [hpl]; exact hic
      unfold piecePorts
      rw [List.getD_eq_getElem _ _ hiD]
      have e : Dn = Dn.take i ++ Dn[i] :: Dn.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hiD, List.take_append_drop]
      conv_lhs => rw [e]
      rw [List.map_append, List.map_cons]
    have := I.occ_Y hqs hW hk
    rw [hsum i (by omega)] at this
    exact this
  · -- the letters of the block
    have hY' : (Cat.flatW (crossWord s.program Y false)).length = Cat.plen s.program (Cat.flatAddr s.program Y, false) := by
      have hYl : Y < s.program.length := lt_of_lt_of_le I.acc (by rw [hmore]; simp)
      simp only [crossWord, Bool.false_eq_true, ↓reduceIte]
      rw [plen_eq]; exact itemLen_eq_qLen (Cat := Cat) (r := s) hYl
    rw [hY', I.plen, ← List.take_length (l := Dn), hsum _ (by rw [hpl])]
    unfold blockOff
    rw [hpl, ← hlenR, List.take_length]

/-! ## The blocks of the stretch `J` -/

/-- The entries of the graft at `Q_y` that read the stretch `J`: the contour of a tree of the right side, the near
side of the crossing of a tree of the left side. -/
def ygNearL : List (Bool × RTree) → List (Option ℕ) → List (ℕ × Bool)
  | [], _ => []
  | f :: fs, nodes =>
    if f.1 then f.2.contour ++ ygNearL fs nodes
    else (match nodes.headD none with
      | some p => [(p, false)]
      | none => []) ++ ygNearL fs nodes.tail

/-- The blocks of the items of the stretch `J`: an item of a tree of the right side alone, the items of a tree of the
left side together. -/
def jBlocksL : List (Bool × RTree) → List (Option ℕ) → List (List RItem)
  | [], _ => []
  | f :: fs, nodes =>
    if f.1 then f.2.ritems.map (fun it => [it]) ++ jBlocksL fs nodes
    else (match nodes.headD none with
      | some _ => [f.2.ritems]
      | none => []) ++ jBlocksL fs nodes.tail

/-- **The entries of the graft at `Q_y` that read `J` come first in its contour.** -/
theorem ygR_contour_near (gs : List (Bool × RTree)) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ)
    (nodes : List (Option ℕ)),
    ∃ X, (ygR (fs ++ gs) keys nodes).contour = ygNearL fs nodes ++ X ∧ (ygNearL fs nodes).length = ygNearCount fs nodes
  | [], keys, nodes => ⟨(ygR gs keys nodes).contour, by simp [ygNearL, ygNearCount]⟩
  | f :: fs, keys, nodes => by
    by_cases hf : f.1 = true
    · obtain ⟨X, hX, hl⟩ := ygR_contour_near gs fs keys nodes
      refine ⟨X, ?_, ?_⟩
      · rw [List.cons_append]
        simp only [ygR, hf, ↓reduceIte, ygNearL, RTree.contour, RForest.contour, List.append_nil, hX,
          List.append_assoc]
      · simp [ygNearL, ygNearCount, hf, hl]
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨X, hX, hl⟩ := ygR_contour_near gs fs keys.tail nodes.tail
      cases hn : nodes.head?.getD none with
      | none =>
        exact ⟨X, by rw [List.cons_append]; simp [ygR, hf', hn, ygNearL, hX], by simp [ygNearL, ygNearCount, hf', hn, hl]⟩
      | some p =>
        refine ⟨X ++ [(p, true)], ?_, by simp [ygNearL, ygNearCount, hf', hn, hl]; omega⟩
        rw [List.cons_append]; simp [ygR, hf', hn, ygNearL, RTree.contour, hX]

theorem ygR_contour_take (fs gs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)) :
    (ygR (fs ++ gs) keys nodes).contour.take (ygNearCount fs nodes) = ygNearL fs nodes := by
  obtain ⟨X, hX, hl⟩ := ygR_contour_near gs fs keys nodes
  rw [hX, ← hl, List.take_left]

/-- **The blocks of `J` are taken in by the entries that read `J`**, along the nodes of the strings of the trees of
the left side written by `leftNodes`. -/
theorem jBlocks_slotsTo (hF : Cat.FlatCat) {s : Record} (hBs : Backward s.program)
    (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {n₀ : ℕ} (rest : List (Bool × RTree)) :
    ∀ (fs : List (Bool × RTree)) (ws : WordProgram), Backward ws → n₀ ≤ ws.length →
      (∀ f ∈ fs, f.2 ∈ s.rtrees ∧ ∀ x ∈ f.2.contour, x.1 < ws.length) →
      (∃ more, s.program = (leftNodes ws (fs ++ rest)).2 ++ more) →
      List.Forall₂ (SlotsTo Cat s n₀) (jBlocksL fs (leftNodes ws (fs ++ rest)).1)
        (ygNearL fs (leftNodes ws (fs ++ rest)).1) ∧
      (jBlocksL fs (leftNodes ws (fs ++ rest)).1).flatten = stretchItemsOf fs
  | [], _, _, _, _, _ => ⟨by simp [jBlocksL, ygNearL], by simp [jBlocksL, stretchItemsOf]⟩
  | f :: fs, ws, hB, hn₀, hfs, hext => by
    have hf₀ := hfs f List.mem_cons_self
    have hfs' : ∀ g ∈ fs, g.2 ∈ s.rtrees ∧ ∀ x ∈ g.2.contour, x.1 < ws.length := fun g hg =>
      hfs g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · have e : leftNodes ws ((f :: fs) ++ rest) = leftNodes ws (fs ++ rest) := by
        simp [leftNodes, h1]
      rw [e] at hext ⊢
      obtain ⟨ih₁, ih₂⟩ := jBlocks_slotsTo (n₀ := n₀) hF hBs hnd rest fs ws hB hn₀ hfs' hext
      refine ⟨?_, ?_⟩
      · simp only [jBlocksL, ygNearL, h1, ↓reduceIte]
        exact List.rel_append (slotsTo_tree hnd hf₀.1 n₀) ih₁
      · simp only [jBlocksL, h1, ↓reduceIte, List.flatten_append, ih₂, stretchItemsOf, List.flatMap_cons]
        congr 1
        have hs1 : ∀ l : List RItem, (l.map fun it => [it]).flatten = l := fun l => by
          induction l with
          | nil => rfl
          | cons a l ih => simp [ih]
        exact hs1 _
    · have h1' : f.1 = false := by simpa using h1
      set c := f.2.contour with hc
      have e : leftNodes ws ((f :: fs) ++ rest) = ((pushAll ws c).1 :: (leftNodes (pushAll ws c).2 (fs ++ rest)).1,
          (leftNodes (pushAll ws c).2 (fs ++ rest)).2) := by
        simp [leftNodes, h1', stringNode, hc]
      rw [e] at hext ⊢
      obtain ⟨⟨mw, hmw⟩, hBw, -, -, -⟩ := pushAll_spec hB c hf₀.2
      have hle : ws.length ≤ (pushAll ws c).2.length := by rw [hmw, List.length_append]; omega
      obtain ⟨ih₁, ih₂⟩ := jBlocks_slotsTo (n₀ := n₀) hF hBs hnd rest fs (pushAll ws c).2 hBw (by omega)
        (fun g hg => ⟨(hfs' g hg).1, fun x hx => lt_of_lt_of_le ((hfs' g hg).2 x hx) hle⟩) hext
      simp only [jBlocksL, ygNearL, h1', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      cases hY : (pushAll ws c).1 with
      | none =>
        have hc0 : c = [] := pushAll_none_iff ws c hY
        have hr0 : f.2.ritems = [] := by
          have := RTree.ritems_length_contour f.2
          rw [← hc, hc0] at this
          exact List.length_eq_zero_iff.mp this
        refine ⟨by simpa using ih₁, ?_⟩
        simp only [List.nil_append, ih₂, stretchItemsOf, List.flatMap_cons, hr0]
      | some Y =>
        obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws c).2 (fs ++ rest)
        obtain ⟨more, hmore⟩ := hext
        have hS := slotsTo_string (Cat := Cat) hF hBs hnd hf₀.1 hB hf₀.2 hn₀
          ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩ hY
        refine ⟨List.Forall₂.cons hS ih₁, ?_⟩
        simp only [List.singleton_append, List.flatten_cons, ih₂, stretchItemsOf, List.flatMap_cons]

/-- **A tree of two records with distinct keys carries the occurrences at the sides of its items alike.** -/
theorem sideOcc_of_tree {s t : Record} (hp : t.program = s.program) (hnds : (s.rtrees.flatMap RTree.keys).Nodup)
    (hndt : (t.rtrees.flatMap RTree.keys).Nodup) {T : RTree} (hTs : T ∈ s.rtrees) (hTt : T ∈ t.rtrees) {it : RItem}
    (hit : it ∈ T.ritems) {q : ℕ} {sd : ℕ × Bool} (h : Record.SideOcc Cat s q it.key it.sideCode sd) :
    Record.SideOcc Cat t q it.key it.sideCode sd := by
  have huniq : ∀ {X : Record}, (X.rtrees.flatMap RTree.keys).Nodup → T ∈ X.rtrees → ∀ U ∈ X.rtrees,
      it.key ∈ U.keys → U = T := by
    intro X hnd hT U hU hkU
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
    obtain ⟨j, hj, hjT⟩ := List.getElem_of_mem hT
    by_contra hne
    have hij : i ≠ j := fun e => hne (by subst e; exact hjT)
    exact flatMap_nodup_disjoint hnd hi hj hij hkU (hjT ▸ RTree.ritems_key_mem _ it hit)
  have hcr : ∀ p, (it.key, p) ∈ Record.crossingItems s → (it.key, p) ∈ Record.crossingItems t := by
    intro p hp'
    obtain ⟨U, hU, hx⟩ := List.mem_flatMap.mp hp'
    have := huniq hnds hTs U hU (RTree.crossKey_mem U _ hx)
    subst this
    exact List.mem_flatMap.mpr ⟨_, hTt, hx⟩
  have hrd : ∀ p e, (it.key, p, e) ∈ Record.readoutItems s → (it.key, p, e) ∈ Record.readoutItems t := by
    intro p e hp'
    obtain ⟨U, hU, hx⟩ := List.mem_flatMap.mp hp'
    have := huniq hnds hTs U hU (RTree.readKey_mem U _ hx)
    subst this
    exact List.mem_flatMap.mpr ⟨_, hTt, hx⟩
  obtain ⟨h1, p', h2, hk⟩ := h
  have hz : ∃ z ∈ T.zitems, z.1 = it := by
    rw [← RTree.zitems_fst] at hit
    obtain ⟨z, hz, e⟩ := List.mem_map.mp hit
    exact ⟨z, hz, e⟩
  obtain ⟨z, hzm, rfl⟩ := hz
  have hsd : Record.sideDual t z.1.key z.1.sideCode = Record.sideDual s z.1.key z.1.sideCode := by
    rw [Record.sideDual_zitems hndt hTt hzm, Record.sideDual_zitems hnds hTs hzm]
  refine ⟨?_, p', ?_, ?_⟩
  · rcases h1 with ⟨p'', hp, hc⟩ | ⟨p'', e, hp, hc⟩
    · exact .inl ⟨p'', hcr _ hp, hc⟩
    · exact .inr ⟨p'', e, hrd _ _ hp, hc⟩
  · rcases h2 with hp | ⟨e, hp⟩
    · exact .inl (hcr _ hp)
    · exact .inr ⟨e, hrd _ _ hp⟩
  · rw [hsd, hp]; exact hk

/-- **An occurrence of a node in the port of an entry is one at the far side of a crossing of its own by the inverse
passage on the node of the dual string of the entry** (the node itself when the entry is read as a dual, a dual of it
written after the node otherwise). -/
theorem fresh_far_sideOcc (hF : Cat.FlatCat) {t : Record} (hBt : Backward t.program)
    (hnd : (t.rtrees.flatMap RTree.keys).Nodup) {κ p : ℕ}
    (hU : RTree.crossing κ p true (.equality .nil) ∈ t.rtrees) {y : ℕ} {b : Bool}
    (hp : (b = true ∧ p = y) ∨ (b = false ∧ p < t.program.length ∧ t.program[p]? = some (.dual y)))
    {q : ℕ} (hq : q < t.program.length) (hqp : q < p) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram t.program) (Cat.flatAddr t.program q) (Cat.flatAddr t.program y, b)) :
    Record.SideOcc Cat t q κ 1 kd := by
  have hzf : ((⟨κ, some true, p⟩ : RItem), (p, true)) ∈ (RTree.crossing κ p true (.equality .nil)).zitems := by
    simp [RTree.zitems, RForest.zitems]
  have hsd := Record.sideDual_zitems hnd hU hzf
  simp only [RItem.sideCode, farSide] at hsd
  have hcr : (κ, p) ∈ Record.crossingItems t :=
    List.mem_flatMap.mpr ⟨_, hU, by simp [RTree.crossingsKN, RForest.crossingsKN]⟩
  refine ⟨.inl ⟨p, hcr, by omega⟩, p, .inl hcr, ?_⟩
  rw [hsd]
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, hpl, hd⟩
  · exact hk
  · rw [portOccs_dual_node (Cat := Cat) hF hBt hpl hq (by omega) hd kd]; exact hk

namespace Record

section Far

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **An occurrence of an old node in the port of an entry of `V` is one at the far side of its fresh crossing** in
the record after the box: the fresh crossing has the inverse passage on the node of the dual string of the entry. -/
theorem slBoxRec_far_sideOcc (hF : Cat.FlatCat) (hBR : Backward R.program)
    (hnd : ((r.slBoxRec ops scale R d N).rtrees.flatMap RTree.keys).Nodup)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) {j : ℕ} (hj : j < (r.slBoxPs ops scale R d N).length)
    (hjV : j < (r.slV d).length) {q : ℕ} (hq : q < (r.slBoxR ops scale d N).1.program.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
      (Cat.flatAddr R.program ((r.slV d)[j]).1, ((r.slV d)[j]).2)) :
    Record.SideOcc Cat (r.slBoxRec ops scale R d N) q ((r.slBoxPs ops scale R d N)[j]).1 1 kd := by
  set PS := r.slBoxPs ops scale R d N with hPS
  set x := PS[j] with hx
  have hxm : x ∈ PS := List.getElem_mem hj
  have hx2 : x.2 = (r.slNV ops scale d N).1.getD j 0 := by
    have e := slBoxPs_snd ops scale r R d N
    rw [← hPS] at e
    have := congrArg (fun l => l.getD j 0) e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      Option.getD_some] at this
    rw [List.getD_eq_getElem?_getD]; exact this
  set U := RTree.crossing x.1 x.2 true (.equality .nil) with hU
  have hUm : U ∈ (r.slBoxRec ops scale R d N).rtrees := by
    rw [slBoxRec_rtrees]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hxm, rfl⟩))
  have hzf : ((⟨x.1, some true, x.2⟩ : RItem), (x.2, true)) ∈ U.zitems := by
    simp [U, RTree.zitems, RForest.zitems]
  have hsd := Record.sideDual_zitems hnd hUm hzf
  simp only [RItem.sideCode, farSide] at hsd
  have hcr : (x.1, x.2) ∈ Record.crossingItems (r.slBoxRec ops scale R d N) :=
    List.mem_flatMap.mpr ⟨U, hUm, by simp [U, RTree.crossingsKN, RForest.crossingsKN]⟩
  refine ⟨.inl ⟨x.2, hcr, by omega⟩, x.2, .inl hcr, ?_⟩
  rw [hsd]
  obtain ⟨more, hmore'⟩ := hNV
  have hmore : R.program = (slRegroupNodes (r.slBoxR ops scale d N).1.program (r.slV d)).2 ++ more := hmore'
  have hx2' : x.2 = (slRegroupNodes (r.slBoxR ops scale d N).1.program (r.slV d)).1.getD j 0 := hx2
  show kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) (Cat.flatAddr R.program x.2, true)
  rcases slRegroupNodes_entry (r.slBoxR ops scale d N).1.program (r.slV d) j hjV with ⟨hb, he⟩ | ⟨hb, hge, hlt, hd⟩
  · rw [List.getD_eq_getElem _ _ hjV] at hb he
    rw [hx2', he]
    rw [hb] at hk; exact hk
  · rw [List.getD_eq_getElem _ _ hjV] at hb hd
    have hxlt : x.2 < R.program.length := by rw [hmore, hx2', List.length_append]; omega
    have hdR : R.program[x.2]? = some (.dual ((r.slV d)[j]).1) := by
      rw [hmore, hx2', List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, ← hd,
        List.getD_eq_getElem _ _ hlt]
    have hqR : q < R.program.length := by
      rw [hmore, List.length_append]
      have := slRegroupNodes_grow (r.slBoxR ops scale d N).1.program (r.slV d)
      obtain ⟨m, hm⟩ := this
      rw [hm, List.length_append]
      omega
    have hne : x.2 ≠ q := by rw [hx2']; omega
    rw [portOccs_dual_node (Cat := Cat) hF hBR hxlt hqR hne hdR kd]
    rw [hb] at hk; exact hk

end Far

end Record

end SymPlGH.Paper.Section14Record
