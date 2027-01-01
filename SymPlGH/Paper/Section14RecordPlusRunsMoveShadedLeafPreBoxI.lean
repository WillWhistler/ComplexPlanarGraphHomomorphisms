module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxLeftCup

/-!
# The runs of the shaded doubled leaf: the cup of the string of `I` (Lemma 14.39(d))

The trees after the re-rooting have their crossings and readout leaves with keys below `2b`, one node a key, nodes
in the program before the move, and the sides and words of the items are those after the re-rooting
(`Record.slRr_treeFacts`). In the face `W`, the cup of the string of `I`, its pieces nested, with the crossing `2b` by
the node of the string joining the items of `I`, moved next to the cup, to their old place, is a cup placed in the face
of the moved items (`Record.cupWrapIn`); it keeps the runs of the diagram and the facts of the row
(`Record.slWrapI_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Facts

variable {r : Record} {d : ℕ}

/-- **The facts of the trees after the re-rooting**, for a record with those trees. -/
theorem Record.slRr_treeFacts (hI : RunInv K r) (h : SLShape r d) (Rc : Record) {s : Record}
    (hp : s.program = Rc.program) (hv : s.vertexTrees = r.sbRrTrees d) (hst : s.stretches = r.stretches) :
    (∀ x ∈ Record.crossingItems s, x.1 < 2 * r.sbKeyBound) ∧
    (∀ x ∈ Record.readoutItems s, x.1 < 2 * r.sbKeyBound) ∧
    (∀ {κ q q' : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
      ((κ, q') ∈ Record.crossingItems s ∨ ∃ e, (κ, q', e) ∈ Record.readoutItems s) → q = q') ∧
    (∀ x ∈ Record.crossingItems s, x.2 < r.program.length) ∧
    (∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length) ∧
    Record.crossingItems s = Record.crossingItems (r.slRr Rc d) ∧
    Record.readoutItems s = Record.readoutItems (r.slRr Rc d) ∧
    Record.sideDual s = Record.sideDual (r.slRr Rc d) ∧ s.itemWord = (r.slRr Rc d).itemWord := by
  have hRI := Record.slRr_rerootItems hI h Rc
  have htrees : s.trees = (r.slRr Rc d).trees := by unfold Record.trees; rw [hv, hst]; rfl
  have hcrS : Record.crossingItems s = Record.crossingItems (r.slRr Rc d) := by
    unfold Record.crossingItems; rw [htrees]
  have hrdS : Record.readoutItems s = Record.readoutItems (r.slRr Rc d) := by
    unfold Record.readoutItems; rw [htrees]
  have hinvS : Record.crossingInvs s = Record.crossingInvs (r.slRr Rc d) := by
    unfold Record.crossingInvs; rw [htrees]
  have hkB : ∀ κ, κ < r.sbKeyBound → rerootKey r.sbKeyBound (r.sbRrKeys d) κ < 2 * r.sbKeyBound := by
    intro κ hκ; unfold rerootKey; split <;> omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun {κ q q'} h₁ h₂ => ?_, fun x hx => ?_, fun x hx => ?_, hcrS, hrdS,
    by funext κ c; unfold Record.sideDual; rw [hinvS],
    Record.itemWord_congr_trees (s := r.slRr Rc d) (s' := s) hp hv hst⟩
  · rw [hcrS] at hx; obtain ⟨y, -, hyB, rfl⟩ := hRI.cross_of' hx; exact hkB _ hyB
  · rw [hrdS] at hx; obtain ⟨y, -, hyB, rfl⟩ := hRI.read_of' hx; exact hkB _ hyB
  · have back : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
        ∃ κ₀, κ₀ < r.sbKeyBound ∧ κ = rerootKey r.sbKeyBound (r.sbRrKeys d) κ₀ ∧
          ((κ₀, q) ∈ Record.crossingItems r ∨ ∃ e, (κ₀, q, e) ∈ Record.readoutItems r) := by
      intro q hq
      rcases hq with hq | ⟨e, hq⟩
      · rw [hcrS] at hq
        obtain ⟨⟨y₁, y₂⟩, hy, hyB, hyx⟩ := hRI.cross_of' hq
        simp only [Prod.mk.injEq] at hyx
        obtain ⟨rfl, rfl⟩ := hyx
        exact ⟨y₁, hyB, rfl, .inl hy⟩
      · rw [hrdS] at hq
        obtain ⟨⟨y₁, y₂, y₃⟩, hy, hyB, hyx⟩ := hRI.read_of' hq
        simp only [Prod.mk.injEq] at hyx
        obtain ⟨rfl, rfl, rfl⟩ := hyx
        exact ⟨y₁, hyB, rfl, .inr ⟨_, hy⟩⟩
    obtain ⟨κ₁, h₁B, e₁, h₁'⟩ := back h₁
    obtain ⟨κ₂, h₂B, e₂, h₂'⟩ := back h₂
    have e := rerootKey_inj h₁B h₂B (e₁.symm.trans e₂)
    subst e
    exact trees_keyNode_unique (ts := r.trees) hI.keysNodup h₁' h₂'
  · rw [hcrS] at hx
    obtain ⟨⟨y₁, y₂⟩, hy, -, rfl⟩ := hRI.cross_of' hx
    exact crossNode_lt_core hI.toCore hy
  · rw [hrdS] at hx
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, -, rfl⟩ := hRI.read_of' hx
    exact readNode_lt_core hI.toCore hy

end Facts

section Step

variable {r Rc : Record} {d : ℕ}

/-- **The cup of the string of `I` in the face `W`**, its pieces nested, with the crossing `2b` by the node of the
string: the hypotheses of a cup placed in the face of the moved items, the expansion of the new content, and the
words of the node of the string and of its pieces. -/
theorem Record.slWrapI_step (hI : RunInv K r) (h : SLShape r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems)
    (hF : Cat.FlatCat) (hT : Rc.WellTyped K)
    (hWN : ∀ p < Rc.program.length, Rc.program.word p ≠ [])
    (hRp : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more)
    (hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {s : Record} (Fs : Record.WrapFacts Cat K s)
    (hshape : s = { r.slRrE Rc d with faces := s.faces }) (hflen : s.faces.length = r.faces.length)
    (hall : ∀ it ∈ s.allItems, it.key < 2 * r.sbKeyBound)
    {lo : Bool} {Pre Mid Post : List RItem}
    (hrd : Record.faceReading (s.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      cupInOld lo Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post)
    {TI₁ TI₂ : List Item} {x₀ : CExpr P.R.signature} {c₀ n₀ : ℕ}
    (hcon : Record.faceContent s (Section14Record.faceOf r (r.graph.L d)) = c₀)
    (hx₀ : Record.ExpAt Cat K Rc c₀ x₀ (TI₁ ++ TI₂))
    (hslots : Cat.pLen s.program (Cat.ports s.program TI₁) = (Record.itemSlots Cat s
      (cupInSite lo Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))))).length)
    (htin : ∀ it ∈ TI₁ ++ TI₂, it.InProgram r.program) (hc₀ : c₀ < n₀)
    (hexI : ∀ j (hj : j < (r.sbIPieces d).length), Rc.exprs[n₀ + j]? =
      some ((slNestCups Rc.program (r.sbIPieces d) n₀ c₀ (itemsWord Rc.program TI₁).length)[j]'(by
        rw [length_slNestCups]; exact hj)))
    (hno : Record.NoOcc Cat K s r.program.length (r.sbParts d).sL.2.length)
    {p : ℕ} (hsI : (r.sbParts d).sI.1 = some p) :
    Record.CupWrapInHyps Cat K s (Section14Record.faceOf r (r.graph.L d)) lo Pre Mid
        ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post
        (if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1) (2 * r.sbKeyBound) p (TI₁, TI₂)
        (r.sbIPieces d) (strDelay r.program.length (r.sbParts d).sI.2.length s.program.length) ∧
      Record.ExpAt Cat K Rc (if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1)
        (Cat.chainE Rc.program x₀ (Cat.cupDatas Rc.program (TI₁, TI₂) (r.sbIPieces d) (r.sbIPieces d).length))
        (TI₁ ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ TI₂) ∧
      s.program.word p = ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap
        s.itemWord ∧
      itemsWord s.program (fwdItems (r.sbIPieces d)) =
        ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord ∧
      p < (r.sbParts d).sI.2.length ∧ r.program.length ≤ (r.sbParts d).sI.2.length := by
  have hRI := Record.slRr_rerootItems hI h Rc
  set B := r.sbKeyBound with hB
  set N := r.sbRrKeys d with hN
  set rl := relabel B N with hrl
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  have hp : s.program = Rc.program := by rw [hshape]; rfl
  have he : s.exprs = Rc.exprs := by rw [hshape]; rfl
  have hv : s.vertexTrees = r.sbRrTrees d := by rw [hshape]; rfl
  have hst : s.stretches = r.stretches := by rw [hshape]; rfl
  have hBs : Backward s.program := Fs.backward
  obtain ⟨tk₁, tk₂, hkey, tcN, trN, tcr, trd, tsd, tiw⟩ := Record.slRr_treeFacts hI h Rc hp hv hst
  set l := stretchContour (r.sbParts d).I with hl
  have hlb : ∀ x ∈ l, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
  obtain ⟨mRc, hmRc⟩ := hRp
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
  obtain ⟨⟨mr, hmr⟩, hBI, hPI⟩ := Record.sb_sI_spec hI d
  have hextI : s.program = (r.sbParts d).sI.2 ++ (mI ++ mRc) := by rw [hp, hmRc, hmI, List.append_assoc]
  have hext : ∃ more, s.program = (pushAll r.program l).2 ++ more := ⟨_, hextI⟩
  have hlohi : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr, List.length_append]; omega
  have hpI := hPI p hsI
  have hRpr : ∃ more, Rc.program = r.program ++ more := ⟨mr ++ mI ++ mRc, by rw [hmRc, hmI, hmr]; simp⟩
  obtain ⟨C, off, I⟩ := pushAll_strInv hF hBs hI.backward l hlb hext p hsI
  obtain ⟨-, hspec⟩ := pushAllPieces_spec hI.backward l hlb
  obtain ⟨-, -, -, hwY, -⟩ := pushAll_spec hI.backward l hlb
  have hpnl : (r.sbIPieces d).length = l.length := length_sbIPieces r d
  have hMvl : ((stretchItemsOf (r.sbParts d).I).map rl).length = l.length := by
    rw [List.length_map, length_stretchItemsOf]
  have hzl : (stretchZ (r.sbParts d).I).length = l.length := by
    rw [hl, ← stretchZ_snd, List.length_map]
  have hZ : ∀ j (hj : j < l.length),
      ((stretchItemsOf (r.sbParts d).I).map rl)[j]'(by rw [hMvl]; exact hj) =
        rl ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hj)).1 ∧
      l.getD j (0, false) = ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hj)).2 := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [List.getElem_map]
      congr 1
      rw [List.getElem_of_eq (stretchZ_fst _).symm, List.getElem_map]
    · rw [List.getD_eq_getElem _ _ hj]
      rw [List.getElem_of_eq (stretchZ_snd _).symm, List.getElem_map]
  have hz : ∀ z ∈ stretchZ (r.sbParts d).I, z.1.node = z.2.1 ∧ z.1.key < B ∧
      Record.sideDual s (rl z.1).key (rl z.1).sideCode = z.2.2 ∧
      (∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r) ∧
      (z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r) ∧
      s.itemWord (rl z.1) = crossWord s.program z.2.1 z.2.2 := by
    intro z hzm
    obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hzm
    have hft : f.2 ∈ r.trees := r.mem_trees_lookup _ f hf
    have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
    obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
    have hsd : Record.sideDual r z.1.key z.1.sideCode = z.2.2 := Record.sideDual_zitems hI.keysNodup hft hzf
    have hritem : z.1 ∈ f.2.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzf
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn f.2 z.1 hritem
    have hc' : ∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r :=
      fun b hb => List.mem_flatMap.mpr ⟨f.2, hft, k₁ b hb⟩
    have hr' : z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r := fun hb => by
      obtain ⟨e, he'⟩ := k₂ hb; exact ⟨e, List.mem_flatMap.mpr ⟨f.2, hft, he'⟩⟩
    have hkey' : z.1.key < B := by
      cases hs : z.1.side with
      | none => obtain ⟨e, he'⟩ := hr' hs; exact hRI.readKeys _ he'
      | some b => exact hRI.crossKeys _ (hc' b hs)
    have hall' : z.1 ∈ r.allItems :=
      hJI z.1 (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hf, hritem⟩)
    have hzl' : z.2.1 < r.program.length := by rw [← hnode]; exact Record.item_node_lt hI hall'
    refine ⟨hnode, hkey', ?_, hc', hr', ?_⟩
    · rw [tsd, hrl, relabel_key_eq, sideCode_relabel, hRI.sideDual hkey']
      exact hsd
    · obtain ⟨mR, hmR⟩ : ∃ m, s.program = r.program ++ m := by rw [hp]; exact hRpr
      rw [tiw, hrl, Record.slRr_itemWord hI h hRpr hall', Record.zitems_itemWord hI.keysNodup hft z hzf]
      unfold crossWord
      rw [hmR, word_prefix _ _ _ hzl']
  have hMvmem : ∀ it ∈ (stretchItemsOf (r.sbParts d).I).map rl,
      ∃ z ∈ stretchZ (r.sbParts d).I, it = rl z.1 := by
    intro it hit
    rw [← stretchZ_fst, List.map_map] at hit
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hit
    exact ⟨z, hzm, rfl⟩
  have hlz : ∀ z ∈ stretchZ (r.sbParts d).I, z.2 ∈ l := fun z hzm => by
    rw [hl, ← stretchZ_snd]; exact List.mem_map_of_mem hzm
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ (pushAllPieces_forall₂ hI.backward l hlb hext)
  have hMvw : ((stretchItemsOf (r.sbParts d).I).map rl).flatMap s.itemWord = itemsString s.program l := by
    rw [← stretchZ_fst, List.map_map, List.flatMap_map, hl, ← stretchZ_snd]
    unfold itemsString
    rw [List.flatMap_map]
    exact List.flatMap_congr fun z hzm => (hz z hzm).2.2.2.2.2
  have hpnw : itemsWord s.program (fwdItems (r.sbIPieces d)) =
      ((stretchItemsOf (r.sbParts d).I).map rl).flatMap s.itemWord := by
    rw [itemsWord_fwdItems', hMvw, Record.sbIPieces_eq, ← hpw]; simp [List.flatMap]; rfl
  have hYw : s.program.word p = ((stretchItemsOf (r.sbParts d).I).map rl).flatMap s.itemWord := by
    have hYl : p < (pushAll r.program l).2.length := hpI
    have h1 : (pushAll r.program l).2.word p = itemsString r.program l := by
      rw [← hwY, show (pushAll r.program l).1 = some p from hsI]; rfl
    have h2 : itemsString r.program l = itemsString s.program l := by
      unfold itemsString
      refine List.flatMap_congr fun x hx => ?_
      unfold crossWord
      have e : s.program = r.program ++ (mr ++ mI ++ mRc) := by
        rw [hextI, show (r.sbParts d).sI.2 = r.program ++ mr from hmr]; simp
      rw [e, word_prefix _ _ _ (hlb x hx)]
    calc s.program.word p = (pushAll r.program l).2.word p := by
          rw [hextI]; exact word_prefix _ _ _ hYl
      _ = itemsString r.program l := h1
      _ = itemsString s.program l := h2
      _ = _ := hMvw.symm
  have htlR : ∀ it ∈ TI₁ ++ TI₂, it.InProgram Rc.program := by
    intro it hit
    have h' := htin it hit
    cases it with
    | node i b =>
      have hi : i < r.program.length := h'
      show i < Rc.program.length
      rw [← hp, hextI, List.length_append]; omega
    | wire a => trivial
  have hneTI : ∀ it ∈ TI₁, it.word Rc.program ≠ [] := by
    intro it hit
    have hip := htlR it (List.mem_append_left _ hit)
    cases it with
    | node i b =>
      have hi : i < Rc.program.length := hip
      cases b
      · exact hWN i hi
      · intro h'
        have := congrArg List.length h'
        rw [show Item.word Rc.program (.node i true) = WordNode.dualWord (Rc.program.word i) from rfl,
          dualWord_length] at this
        exact hWN i hi (List.length_eq_zero_iff.mp this)
    | wire a => simp [Item.word]
  have hXc := slNestCups_expAt (Cat := Cat) (K := K) hT (TI₁, TI₂) (r.sbIPieces d) n₀ c₀ hneTI hc₀ hexI
    (fun y hy => hWN y (by rw [← hp, hextI, List.length_append]; have := I.dLt y hy; change y < (r.sbParts d).sI.2.length at this; omega))
    hx₀
  have hfa : iW < s.faces.length := by rw [hflen]; exact hWlt
  have keysEq : (Record.crossingInvs s).map Prod.fst = (Record.crossingItems s).map Prod.fst := by
    unfold Record.crossingInvs Record.crossingItems
    rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext t; exact RTree.crossingsKI_map_fst t
  refine ⟨?_, hXc, hYw, hpnw, hpI, hlohi⟩
  refine Record.cupStringIn_hyps (lo' := r.program.length) (hi := (r.sbParts d).sI.2.length)
    (w' := (r.sbParts d).sI.2) (ws₀ := r.program) Fs hF hfa hrd
    (by rw [hcon, exprLegs_congr hp he]; exact hx₀.2) hslots ?_
    (fun q hm => absurd (tk₁ _ hm) (lt_irrefl _)) (fun q e hm => absurd (tk₂ _ hm) (lt_irrefl _))
    (fun it hit => (hall it hit).ne) ?_ ⟨_, hextI⟩ rfl hlohi I (by rw [hpnl, hMvl]) ?_ ?_ ?_ ?_
    hkey ?_ ?_ ?_ tcN trN rfl htin
  · rw [nodeTagged_congr hp he, hp, nodeTagged_eq_of_plusAt hXc.1, hcon, nodeTagged_eq_of_plusAt hx₀.1]
  · intro hm
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
    have hx' : x.1 ∈ (Record.crossingItems s).map Prod.fst := by rw [← keysEq]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hx'
    have := tk₁ y hy
    omega
  · intro j hj
    have hjl : j < l.length := by rw [← hMvl]; exact hj
    obtain ⟨e₁, e₂⟩ := hZ j hjl
    have hzm : (stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl) ∈ stretchZ (r.sbParts d).I :=
      List.getElem_mem _
    obtain ⟨hnode, -, hsd, -, -, -⟩ := hz _ hzm
    have hzl' := hlb _ (hlz _ hzm)
    obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
    rw [e₂] at hsf hstr
    have hpj : j < (r.sbIPieces d).length := by rw [hpnl]; exact hjl
    have epn : (r.sbIPieces d)[j]'hpj = (r.sbIPieces d).getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
    have e₁' : ((stretchItemsOf (r.sbParts d).I).map rl)[j]'hj =
        rl ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl)).1 := e₁
    rw [e₁', epn]
    simp only [hsd]
    simp only [hrl, relabel_node, hnode]
    cases hb : ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl)).2.2 with
    | false => exact .inl ⟨hsf hb, rfl⟩
    | true =>
      obtain ⟨h₁, h₂, h₃⟩ := hstr hb
      have h₁' : r.program.length ≤ (r.sbIPieces d).getD j 0 := h₁
      have h₂' : (r.sbIPieces d).getD j 0 < (r.sbParts d).sI.2.length := h₂
      refine .inr ⟨by omega, by rw [hextI, List.length_append]; omega, ?_, rfl⟩
      rw [getD_of_ext' hextI h₂']; exact h₃
  · intro j hj hne
    have hjl : j < l.length := by rw [← hMvl]; exact hj
    obtain ⟨e₁, e₂⟩ := hZ j hjl
    have hzm : (stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl) ∈ stretchZ (r.sbParts d).I :=
      List.getElem_mem _
    obtain ⟨hnode, -, -, -, -, -⟩ := hz _ hzm
    obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
    rw [e₂] at hsf hstr
    have hpj : j < (r.sbIPieces d).length := by rw [hpnl]; exact hjl
    have epn : (r.sbIPieces d)[j]'hpj = (r.sbIPieces d).getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
    have e₁' : ((stretchItemsOf (r.sbParts d).I).map rl)[j]'hj =
        rl ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl)).1 := e₁
    rw [e₁'] at hne
    rw [epn] at hne ⊢
    simp only [hrl, relabel_node, hnode] at hne ⊢
    cases hb : ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl)).2.2 with
    | false => exact absurd (hsf hb) hne
    | true => obtain ⟨h₁, h₂, -⟩ := hstr hb; exact ⟨h₁, h₂⟩
  · intro it hit
    obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
    rw [hrl, relabel_node, (hz z hzm).1]
    exact hlb _ (hlz z hzm)
  · intro it hit
    obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
    obtain ⟨-, hkz, -, hcz, hrz, -⟩ := hz z hzm
    refine ⟨fun b hb => ?_, fun hb => ?_⟩
    · obtain ⟨b', hb'⟩ := relabel_side_some B N z.1 hb
      rw [tcr, relabel_key_eq, relabel_node]
      exact hRI.cross_of (hcz b' hb')
    · obtain ⟨e, he'⟩ := hrz ((relabel_side_none B N z.1).mp hb)
      refine ⟨e, ?_⟩
      rw [trd, relabel_key_eq, relabel_node]
      exact hRI.read_of he'
  · intro q hq
    rcases pushAll_reach_back hI.backward l hlb hext p hsI hq with h' | ⟨x, hx, hr⟩
    · exact .inl h'
    · rw [hl, ← stretchZ_snd] at hx
      obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
      refine .inr ⟨rl z.1, ?_, ?_⟩
      · rw [← stretchZ_fst, List.map_map]; exact List.mem_map_of_mem hzm
      · rw [hrl, relabel_node, (hz z hzm).1]; exact hr
  · intro q h₁ h₂ c' o
    rw [getD_of_ext' hextI h₂]
    exact pushAll_noLetterS r.program l q h₁ h₂ c' o
  · exact fun q h₁ h₂ hpos Bk => hno q h₁ (by
      have : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [hmI]; simp
      omega) hpos Bk

end Step

end SymPlGH.Paper.Section14Record
