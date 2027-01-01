module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxLeft
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLStart

/-!
# The runs of the shaded doubled leaf: the cup of one tree of the left side (Lemma
14.39(d))

The cup of the string of a tree of the left side, its pieces nested in the middle of the cups so far, with the crossing
of the tree joining the items of the tree, moved next to the cup, to their old places in `W`, is a cup placed in the face
of the moved items (`Record.cupWrapIn`); it keeps the runs of the diagram and the record between two steps
(`Record.SlLeftState.cup`). So do the cups of all the trees still to come (`Record.SlLeftState.run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Cup

variable {r Rc : Record} {d : ℕ} {lo : Bool} {Q₁ Q₂ Q₃ : List RItem} {TL₁ TL₂ : List Item}
  {x₁ : CExpr P.R.signature}

/-- **The cup of a tree of the left side** with a string keeps the runs of the diagram and the record between two
steps. -/
theorem Record.SlLeftState.cup (hI : RunInv K r) (h : SLShape r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hT : Rc.WellTyped K)
    (hWN : ∀ p < Rc.program.length, Rc.program.word p ≠ [])
    (hWL : Cat.WordsListed Rc.program) (hOW : Cat.OldWords Rc.program)
    (hRp : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more)
    (hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {n₁ c₁ : ℕ} (hc₁ : c₁ < n₁)
    (hexL : ∀ j (hj : j < (r.sbLeftPieces d).length), Rc.exprs[n₁ + j]? =
      some ((slNestCups Rc.program (r.sbLeftPieces d) n₁ c₁ (itemsWord Rc.program TL₁).length)[j]'(by
        rw [length_slNestCups]; exact hj)))
    (hx₁ : Record.ExpAt Cat K Rc c₁ x₁ (TL₁ ++ TL₂))
    {s : Record} {f : Bool × RTree} {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ}
    {A₁ B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)}
    (st : Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = false) {Y : ℕ} (hY : (pushAll ws f.2.contour).1 = some Y) :
    ∃ s₃ : Record, Record.RunLink Cat K s s₃ ∧
      Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s₃ fs (pushAll ws f.2.contour).2 (k + 1)
        (Prev ++ pushAllPieces ws f.2.contour) (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩ :: B₁) (N₂ ++ [⟨(2 * r.sbKeyBound + 1 + k), some true, Y⟩])
        (CrD ++ [(0, .crossing (2 * r.sbKeyBound + 1 + k) Y false (.equality .nil))]) := by
  have hRI := Record.slRr_rerootItems hI h Rc
  have hp := st.prog
  have he := st.exprs
  have hBs : Backward s.program := st.wf.backward
  have hWLs : Cat.WordsListed s.program := hp ▸ hWL
  have hOWs : Cat.OldWords s.program := hp ▸ hOW
  set c := f.2.contour with hcdef
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  -- the tree
  have hfJI := st.fsSub f List.mem_cons_self
  have hft : f.2 ∈ r.trees := by
    rcases List.mem_append.mp hfJI with h' | h'
    · exact r.mem_trees_lookup _ f h'
    · exact r.mem_trees_lookup _ f h'
  have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
  obtain ⟨mws, hmws⟩ := st.wsExt
  obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
  have hwsR : r.program.length ≤ ws.length := by
    rw [hmws, List.length_append, hmr, List.length_append]; omega
  have hlb : ∀ x ∈ c, x.1 < ws.length := fun x hx => by
    have := RTree.contour_below f.2 (Record.fine_tree hI hft).1 x hx
    omega
  -- the program
  have hln : leftNodes ws (f :: fs) = ((pushAll ws c).1 :: (leftNodes (pushAll ws c).2 fs).1,
      (leftNodes (pushAll ws c).2 fs).2) := by
    simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
  obtain ⟨more, hmore⟩ := st.ext
  rw [hln] at hmore
  obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws c).2 fs
  have hext : ∃ more, s.program = (pushAll ws c).2 ++ more := ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩
  obtain ⟨⟨mw, hmw⟩, hBw', hacc, hwY, -⟩ := pushAll_spec st.wsB c hlb
  have hlohi : ws.length ≤ (pushAll ws c).2.length := by rw [hmw, List.length_append]; omega
  have hwL : (pushAll ws c).2.length ≤ (r.sbParts d).sL.2.length := by
    have e := st.endProg; rw [hln] at e; rw [← e, hm₂, List.length_append]; omega
  obtain ⟨C, off, I⟩ := pushAll_strInv hF hBs st.wsB c hlb hext Y hY
  obtain ⟨-, hspec⟩ := pushAllPieces_spec st.wsB c hlb
  -- the items of the tree with the entries of its contour
  have hkB : ∀ κ, κ < r.sbKeyBound → rerootKey r.sbKeyBound (r.sbRrKeys d) κ < 2 * r.sbKeyBound := by
    intro κ hκ; unfold rerootKey; split <;> omega
  have hRpr : ∃ more, Rc.program = r.program ++ more := by
    obtain ⟨m, hm⟩ := hRp
    obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
    exact ⟨mr ++ mI ++ m, by rw [hm, hmI, hmr]; simp⟩
  have hz : ∀ z ∈ f.2.zitems, z.1.node = z.2.1 ∧ z.1.key < r.sbKeyBound ∧
      Record.sideDual s (rl z.1).key (rl z.1).sideCode = z.2.2 ∧
      (∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r) ∧
      (z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r) ∧
      s.itemWord (rl z.1) = crossWord s.program z.2.1 z.2.2 := by
    intro z hzf
    obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
    have hsd : Record.sideDual r z.1.key z.1.sideCode = z.2.2 := Record.sideDual_zitems hI.keysNodup hft hzf
    have hritem : z.1 ∈ f.2.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzf
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn f.2 z.1 hritem
    have hc' : ∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r :=
      fun b hb => List.mem_flatMap.mpr ⟨f.2, hft, k₁ b hb⟩
    have hr' : z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r := fun hb => by
      obtain ⟨e, he'⟩ := k₂ hb; exact ⟨e, List.mem_flatMap.mpr ⟨f.2, hft, he'⟩⟩
    have hkey' : z.1.key < r.sbKeyBound := by
      cases hs : z.1.side with
      | none => obtain ⟨e, he'⟩ := hr' hs; exact hRI.readKeys _ he'
      | some b => exact hRI.crossKeys _ (hc' b hs)
    have hk2 : (rl z.1).key < 2 * r.sbKeyBound := by rw [hrl, relabel_key_eq]; exact hkB _ hkey'
    have hall : z.1 ∈ r.allItems := hJI z.1 (List.mem_flatMap.mpr ⟨f, hfJI, hritem⟩)
    have hzl : z.2.1 < r.program.length := by rw [← hnode]; exact Record.item_node_lt hI hall
    refine ⟨hnode, hkey', ?_, hc', hr', ?_⟩
    · rw [st.sdOld _ hk2, hrl, relabel_key_eq, sideCode_relabel, hRI.sideDual hkey']
      exact hsd
    · obtain ⟨mR, hmR⟩ : ∃ m, s.program = r.program ++ m := by rw [hp]; exact hRpr
      rw [st.iwOld _ hk2, hrl, Record.slRr_itemWord hI h hRpr hall, Record.zitems_itemWord hI.keysNodup hft z hzf]
      unfold crossWord
      rw [hmR, word_prefix _ _ _ hzl]
  -- the pieces
  set pn := pushAllPieces ws c with hpn
  have hcne : c ≠ [] := by intro e; rw [e] at hY; simp [pushAll] at hY
  have hpnl : pn.length = c.length := length_pushAllPieces ws c
  have hdl : ∀ y ∈ pn, y < (pushAll ws c).2.length := fun y hy => I.dLt y hy
  obtain ⟨mRc, hmRc⟩ := hRp
  have hRcL : ∀ y, y < (pushAll ws c).2.length → y < Rc.program.length := fun y hy => by
    rw [hmRc, List.length_append]; omega
  -- the content after the cups of the tree
  have hpieces : r.sbLeftPieces d = (Prev ++ pn) ++ leftPieces (pushAll ws c).2 fs := by
    rw [← st.pieces, leftPieces_cons_left ws f fs hf, List.append_assoc]
  have htlR : ∀ it ∈ TL₁ ++ TL₂, it.InProgram Rc.program := by
    intro it hit
    have h' := st.tlIn it hit
    cases it with
    | node i b =>
      have hi : i < (r.sbParts d).sI.2.length := h'
      show i < Rc.program.length
      have : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by
        obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
        rw [hmI]; simp
      rw [hmRc, List.length_append]; omega
    | wire a => trivial
  have hneTL : ∀ it ∈ TL₁, it.word Rc.program ≠ [] := by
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
  have hprevR : ∀ q ∈ Prev, q < Rc.program.length := fun q hq => by
    have := st.prevLt q hq; have := hlohi; exact hRcL q (by omega)
  have hXn := slNestCups_expAt (Cat := Cat) (K := K) hT (TL₁, TL₂) (Prev ++ pn) n₁ c₁ hneTL hc₁
    (fun j hj => by
      have hj' : j < (r.sbLeftPieces d).length := by rw [hpieces, List.length_append]; omega
      rw [hexL j hj']
      congr 1
      have := slNestCups_append_getElem Rc.program (Prev ++ pn) (leftPieces (pushAll ws c).2 fs) n₁ c₁
        (itemsWord Rc.program TL₁).length j hj
      rw [← this]
      congr 1
      rw [hpieces])
    (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact hWN y (hprevR y hy)
      · exact hWN y (hRcL y (hdl y hy)))
    hx₁
  have hPpn : Prev ++ pn ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_append, List.length_nil] at this
    have := List.length_pos_of_ne_nil hcne
    omega
  set c' := (if Prev ++ pn = [] then c₁ else n₁ + (Prev ++ pn).length - 1) with hc'
  have hXc : Record.ExpAt Cat K Rc c'
      (Cat.chainE Rc.program x₁ (Cat.cupDatas Rc.program (TL₁, TL₂) (Prev ++ pn) (Prev ++ pn).length))
      (TL₁ ++ fwdItems (Prev ++ pn) ++ dualRevItems (Prev ++ pn) ++ TL₂) := hXn
  -- the items of the tree, with the entries of its contour
  have hzl : f.2.zitems.length = c.length := by rw [hcdef, ← RTree.zitems_snd, List.length_map]
  have hMvl : (f.2.ritems.map rl).length = c.length := by
    rw [List.length_map, ← RTree.zitems_fst, List.length_map, hzl]
  have hZ : ∀ j (hj : j < c.length),
      (f.2.ritems.map rl)[j]'(by rw [hMvl]; exact hj) = rl (f.2.zitems[j]'(by rw [hzl]; exact hj)).1 ∧
      c.getD j (0, false) = (f.2.zitems[j]'(by rw [hzl]; exact hj)).2 := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [List.getElem_map]
      congr 1
      rw [List.getElem_of_eq (RTree.zitems_fst f.2).symm, List.getElem_map]
    · rw [List.getD_eq_getElem _ _ hj, List.getElem_of_eq (RTree.zitems_snd f.2).symm, List.getElem_map]
  have hMvmem : ∀ it ∈ f.2.ritems.map rl, ∃ z ∈ f.2.zitems, it = rl z.1 := by
    intro it hit
    rw [← RTree.zitems_fst, List.map_map] at hit
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hit
    exact ⟨z, hzm, rfl⟩
  have hcz : ∀ z ∈ f.2.zitems, z.2 ∈ c := fun z hzm => by
    rw [hcdef, ← RTree.zitems_snd]; exact List.mem_map_of_mem hzm
  -- the words of the moved items
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ (pushAllPieces_forall₂ st.wsB c hlb hext)
  have hMvw : (f.2.ritems.map rl).flatMap s.itemWord = itemsString s.program c := by
    rw [← RTree.zitems_fst, List.map_map, List.flatMap_map, hcdef, ← RTree.zitems_snd]
    unfold itemsString
    rw [List.flatMap_map]
    exact List.flatMap_congr fun z hzm => (hz z hzm).2.2.2.2.2
  have hpnw : itemsWord s.program (fwdItems pn) = (f.2.ritems.map rl).flatMap s.itemWord := by
    rw [itemsWord_fwdItems', hMvw, ← hpw]; simp [List.flatMap]; rfl
  have hYw : s.program.word Y = (f.2.ritems.map rl).flatMap s.itemWord := by
    obtain ⟨m, hm⟩ := hext
    have hYl : Y < (pushAll ws c).2.length := hacc Y hY
    have h1 : (pushAll ws c).2.word Y = itemsString ws c := by rw [← hwY, hY]; rfl
    have h2 : itemsString ws c = itemsString s.program c := by
      unfold itemsString
      refine List.flatMap_congr fun x hx => ?_
      unfold crossWord
      rw [hm, hmw, List.append_assoc, word_prefix _ _ _ (hlb x hx)]
    calc s.program.word Y = (pushAll ws c).2.word Y := by rw [hm]; exact word_prefix _ _ _ hYl
      _ = itemsString ws c := h1
      _ = itemsString s.program c := h2
      _ = _ := hMvw.symm
  -- the hypotheses of the placed cup
  have hfa : iW < s.faces.length := by rw [st.flen]; exact hWlt
  set Tr := (stretchItemsOf fs).map rl with hTr
  set Mv := f.2.ritems.map rl with hMv
  have hTf : (stretchItemsOf (f :: fs)).map rl = Mv ++ Tr := by
    simp [hTr, hMv, stretchItemsOf, List.flatMap_cons]
  have hrd := st.rd
  rw [hTf] at hrd
  have hrA : Record.faceReading (s.faces.getD iW ([], [], 0)) =
      cupInOld lo (slLeftPre lo Q₁ A₁ N₂) (slLeftMid lo Q₂ A₁ B₁ N₂ Tr) Mv (slLeftPost lo Q₃ B₁ Tr) := by
    rw [hrd, slLeft_old]
  have keysEq : (Record.crossingInvs s).map Prod.fst = (Record.crossingItems s).map Prod.fst := by
    unfold Record.crossingInvs Record.crossingItems
    rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext t; exact RTree.crossingsKI_map_fst t
  have hstl := st.slots
  have hswA := st.wordsA
  have hswB := st.wordsB
  rw [hTf] at hstl hswA hswB
  have Hy : Record.CupWrapInHyps Cat K s iW lo (slLeftPre lo Q₁ A₁ N₂) (slLeftMid lo Q₂ A₁ B₁ N₂ Tr) Mv
      (slLeftPost lo Q₃ B₁ Tr) c' (2 * r.sbKeyBound + 1 + k) Y (TL₁ ++ fwdItems Prev, dualRevItems Prev ++ TL₂) pn
      (strDelay ws.length (pushAll ws c).2.length s.program.length) := by
    refine Record.cupStringIn_hyps (lo' := ws.length) (hi := (pushAll ws c).2.length) (w' := (pushAll ws c).2)
      (ws₀ := ws) st.wf hF hfa hrA ?_ ?_ ?_
      (fun q hm => absurd (st.keysC _ hm) (lt_irrefl _))
      (fun q e hm => by have := st.keysR _ hm; simp only at this; omega)
      (fun it hit => (st.keysI it hit).ne) ?_ hext rfl hlohi I (by rw [hpnl, hMvl]) ?_ ?_ ?_ ?_
      st.key ?_ ?_ ?_ st.crN (fun x hx => by have := st.rdN x hx; omega) rfl ?_
    · rw [exprLegs_congr hp he, st.exp.2]; simp
    · rw [slLeft_site]; exact hstl
    · rw [nodeTagged_congr hp he, hp, nodeTagged_eq_of_plusAt hXc.1, nodeTagged_eq_of_plusAt st.exp.1,
        List.length_append, cupDatas_append (Cat := Cat) _ _ Prev pn pn.length le_rfl, chainE_append,
        cupDatas_prefix (Cat := Cat) _ _ Prev pn Prev.length le_rfl]
    · intro hm
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
      have hx' : x.1 ∈ (Record.crossingItems s).map Prod.fst := by rw [← keysEq]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hx'
      have := st.keysC y hy
      omega
    · intro j hj
      have hjl : j < c.length := by rw [← hMvl]; exact hj
      obtain ⟨e₁, e₂⟩ := hZ j hjl
      have hzm : f.2.zitems[j]'(by rw [hzl]; exact hjl) ∈ f.2.zitems := List.getElem_mem _
      obtain ⟨hnode, -, hsd, -, -, -⟩ := hz _ hzm
      have hzl' := hlb _ (hcz _ hzm)
      obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
      rw [e₂] at hsf hstr
      have hpj : j < pn.length := by rw [hpnl]; exact hjl
      have epn : pn[j]'hpj = pn.getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
      have e₁' : Mv[j]'hj = rl (f.2.zitems[j]'(by rw [hzl]; exact hjl)).1 := e₁
      rw [e₁', epn]
      simp only [hsd]
      simp only [hrl, relabel_node, hnode]
      cases hb : (f.2.zitems[j]'(by rw [hzl]; exact hjl)).2.2 with
      | false => exact .inl ⟨hsf hb, rfl⟩
      | true =>
        obtain ⟨h₁, h₂, h₃⟩ := hstr hb
        obtain ⟨m, hm⟩ := hext
        refine .inr ⟨by omega, by rw [hm, List.length_append]; omega, ?_, rfl⟩
        rw [getD_of_ext' hm h₂]; exact h₃
    · intro j hj hne
      have hjl : j < c.length := by rw [← hMvl]; exact hj
      obtain ⟨e₁, e₂⟩ := hZ j hjl
      have hzm : f.2.zitems[j]'(by rw [hzl]; exact hjl) ∈ f.2.zitems := List.getElem_mem _
      obtain ⟨hnode, -, -, -, -, -⟩ := hz _ hzm
      obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
      rw [e₂] at hsf hstr
      have hpj : j < pn.length := by rw [hpnl]; exact hjl
      have epn : pn[j]'hpj = pn.getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
      have e₁' : Mv[j]'hj = rl (f.2.zitems[j]'(by rw [hzl]; exact hjl)).1 := e₁
      rw [e₁'] at hne
      rw [epn] at hne ⊢
      simp only [hrl, relabel_node, hnode] at hne ⊢
      cases hb : (f.2.zitems[j]'(by rw [hzl]; exact hjl)).2.2 with
      | false => exact absurd (hsf hb) hne
      | true => obtain ⟨h₁, h₂, -⟩ := hstr hb; exact ⟨h₁, h₂⟩
    · intro it hit
      obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
      rw [hrl, relabel_node, (hz z hzm).1]
      exact hlb _ (hcz z hzm)
    · intro it hit
      obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
      obtain ⟨-, hkz, -, hcz', hrz, -⟩ := hz z hzm
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · obtain ⟨b', hb'⟩ := relabel_side_some _ _ z.1 hb
        rw [hrl, relabel_key_eq, relabel_node]
        exact st.crossOld _ (hRI.cross_of (hcz' b' hb'))
      · obtain ⟨e, he'⟩ := hrz ((relabel_side_none _ _ z.1).mp hb)
        refine ⟨e, ?_⟩
        rw [hrl, relabel_key_eq, relabel_node, st.readEq]
        exact hRI.read_of he'
    · intro q hq
      rcases pushAll_reach_back st.wsB c hlb hext Y hY hq with h' | ⟨x, hx, hr⟩
      · exact .inl h'
      · rw [hcdef, ← RTree.zitems_snd] at hx
        obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
        refine .inr ⟨rl z.1, ?_, ?_⟩
        · rw [hMv, ← RTree.zitems_fst, List.map_map]; exact List.mem_map_of_mem hzm
        · rw [hrl, relabel_node, (hz z hzm).1]; exact hr
    · intro q h₁ h₂ c₀ o
      obtain ⟨m, hm⟩ := hext
      rw [getD_of_ext' hm h₂]
      exact pushAll_noLetterS ws c q h₁ h₂ c₀ o
    · exact fun q h₁ h₂ hpos Bk => st.noOcc q h₁ (by omega) hpos Bk
    · intro it hit
      have hsI : ∀ it ∈ TL₁ ++ TL₂, it.InProgram ws := by
        intro it hit
        have h' := st.tlIn it hit
        cases it with
        | node i b => show i < ws.length; have : i < (r.sbParts d).sI.2.length := h'; rw [hmws, List.length_append]; omega
        | wire a => trivial
      simp only [List.mem_append] at hit
      rcases hit with (hit | hit) | (hit | hit)
      · exact hsI it (List.mem_append_left _ hit)
      · simp only [fwdItems, List.mem_map] at hit
        obtain ⟨q, hq, rfl⟩ := hit
        exact st.prevLt q hq
      · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
        obtain ⟨q, hq, rfl⟩ := hit
        exact st.prevLt q hq
      · exact hsI it (List.mem_append_right _ hit)
  -- the step
  obtain ⟨H, Cc⟩ := Record.cupWrapIn_data st.wf hK hWLs hOWs Hy
  have hL := Record.cupWrapIn_link st.wf hK hWLs hOWs Hy
  have hlegs' : s.exprLegs K c' = some ([], (TL₁ ++ fwdItems Prev, dualRevItems Prev ++ TL₂).1 ++ fwdItems pn ++
      dualRevItems pn ++ (TL₁ ++ fwdItems Prev, dualRevItems Prev ++ TL₂).2) := by
    rw [exprLegs_congr hp he, hXc.2, fwdItems_append, dualRevItems_append]; simp
  have F₃ := Record.cupWrapIn_facts st.wf hK hWLs hOWs Hy hlegs'
    (by rw [slLeft_site]; exact hswA) (by rw [slLeft_rest]; exact hswB) hpnw hYw
  set s₃ := s.cupWrapIn iW (cupInNew lo (slLeftPre lo Q₁ A₁ N₂) (slLeftMid lo Q₂ A₁ B₁ N₂ Tr) Mv
    (slLeftPost lo Q₃ B₁ Tr) (2 * r.sbKeyBound + 1 + k) Y) c' (2 * r.sbKeyBound + 1 + k) Y with hs₃
  have hno₃ : Record.NoOcc Cat K s₃ (pushAll ws c).2.length (r.sbParts d).sL.2.length :=
    Record.NoOcc.cupSub H Cc (by rw [hp, hmRc, List.length_append]; omega)
      (fun q h₁ h₂ => strDelay_out (by rw [hp, hmRc, List.length_append]; omega) (fun hm => by omega))
      (fun q h₁ h₂ hpos Bk => st.noOcc q (by omega) h₂ hpos Bk)
  have hallK : ∀ it ∈ s.allItems, it.key ≠ (2 * r.sbKeyBound + 1 + k) := fun it hit => (st.keysI it hit).ne
  have hmemW : ∀ it ∈ slLeftRead lo Q₁ Q₂ Q₃ A₁ B₁ N₂ (Mv ++ Tr), it ∈ s.allItems := by
    intro it hit
    rw [← hrd] at hit
    exact (mem_allItems_faces s it).mpr ⟨_, hfa, hit⟩
  have hiw₃ : ∀ it : RItem, it.key ≠ (2 * r.sbKeyBound + 1 + k) → s₃.itemWord it = s.itemWord it :=
    fun it h' => Record.cupWrapIn_itemWord_ne s _ _ _ _ _ h'
  have hiwL : ∀ l : List RItem, (∀ it ∈ l, it ∈ slLeftRead lo Q₁ Q₂ Q₃ A₁ B₁ N₂ (Mv ++ Tr)) →
      l.flatMap s₃.itemWord = l.flatMap s.itemWord :=
    fun l hl => List.flatMap_congr fun it hit => hiw₃ it (hallK it (hmemW it (hl it hit)))
  have hinv₃ : ∀ t ∈ s.rtrees, RTree.invOf (2 * r.sbKeyBound + 1 + k) t = none := by
    intro t ht
    cases hio : RTree.invOf (2 * r.sbKeyBound + 1 + k) t with
    | none => rfl
    | some v =>
      exfalso
      have hk : (2 * r.sbKeyBound + 1 + k) ∈ t.crossingKeys := RTree.invOf_some_mem _ _ hio
      rw [← RTree.crossingKeys_map] at hk
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hk
      have hxs : x ∈ Record.crossingItems s := List.mem_flatMap.mpr ⟨t, ht, hx⟩
      have := st.keysC x hxs
      omega
  have hK₀w : s₃.itemWord ⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩ = WordNode.dualWord (s.program.word Y) := by
    unfold Record.itemWord
    rw [Record.cupWrapIn_invOf_self s _ _ _ _ _ hinv₃]
    rfl
  have hK₁w : s₃.itemWord ⟨(2 * r.sbKeyBound + 1 + k), some true, Y⟩ = s.program.word Y := by
    unfold Record.itemWord
    rw [Record.cupWrapIn_invOf_self s _ _ _ _ _ hinv₃]
    rfl
  have hback : ∀ {κ q : ℕ}, ((κ, q) ∈ Record.crossingItems s₃ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₃) →
      (κ = (2 * r.sbKeyBound + 1 + k) ∧ q = Y) ∨
        ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) := by
    intro κ q hq
    rcases hq with hq | ⟨e, hq⟩
    · rcases (Record.cupWrapIn_cross s _ _ _ _ _ _).mp hq with e' | hq'
      · simp only [Prod.mk.injEq] at e'; exact .inl e'
      · exact .inr (.inl hq')
    · rw [hs₃, Record.cupWrapIn_reads] at hq; exact .inr (.inr ⟨e, hq⟩)
  have hLM := Hy.hLM
  have hLY := Hy.hLY
  refine ⟨s₃, hL, ?_⟩
  refine
    { wf := F₃
      shape := by rw [hs₃]; unfold Record.cupWrapIn; rw [st.shape]
      vtrees := by show s.vertexTrees ++ _ = _; rw [st.vtrees, List.append_assoc]
      flen := by rw [hs₃, Record.cupWrapIn_faces_length, st.flen]
      ext := ⟨more, hmore⟩
      endProg := by have e := st.endProg; rw [hln] at e; exact e
      wsExt := ⟨mws ++ mw, by rw [hmw, hmws, List.append_assoc]⟩
      wsB := hBw'
      noOcc := hno₃
      rd := by rw [hs₃, Record.cupWrapIn_getD_A s _ _ _ _ _ hfa, faceReading_single, slLeft_new]
      node := by rw [hs₃, Record.cupWrapIn_content_A s _ _ _ _ _ hfa]
      exp := by rw [hs₃, Record.cupWrapIn_content_A s _ _ _ _ _ hfa]; exact hXc
      slots := ?_
      wordsA := ?_
      wordsB := ?_
      prevLt := fun q hq => by
        rcases List.mem_append.mp hq with h' | h'
        · have := st.prevLt q h'; omega
        · exact hdl q h'
      tlIn := st.tlIn
      pieces := hpieces.symm
      keysI := fun it hit => by
        have hp' := (Record.cupWrapIn_allItems (K₀ := (2 * r.sbKeyBound + 1 + k)) (Y := Y) (c' := c') hfa hrA).subset hit
        rcases List.mem_append.mp hp' with h' | h'
        · have := st.keysI it h'; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with rfl | rfl <;> (simp only; omega)
      keysC := fun x hx => by
        rcases (Record.cupWrapIn_cross s _ _ _ _ _ x).mp hx with rfl | h'
        · simp only; omega
        · have := st.keysC x h'; omega
      keysR := fun x hx => by rw [hs₃, Record.cupWrapIn_reads] at hx; exact st.keysR x hx
      key := fun {κ q q'} h₁ h₂ => by
        rcases hback h₁ with ⟨e₁, rfl⟩ | h₁' <;> rcases hback h₂ with ⟨e₂, rfl⟩ | h₂'
        · rfl
        · exfalso
          subst e₁
          rcases h₂' with h₂' | ⟨e, h₂'⟩
          · have := st.keysC _ h₂'; simp only at this; omega
          · have := st.keysR _ h₂'; simp only at this; omega
        · exfalso
          subst e₂
          rcases h₁' with h₁' | ⟨e, h₁'⟩
          · have := st.keysC _ h₁'; simp only at this; omega
          · have := st.keysR _ h₁'; simp only at this; omega
        · exact st.key h₁' h₂'
      crN := fun x hx => by
        rcases (Record.cupWrapIn_cross s _ _ _ _ _ x).mp hx with rfl | h'
        · exact hacc Y hY
        · have := st.crN x h'; omega
      rdN := fun x hx => by rw [hs₃, Record.cupWrapIn_reads] at hx; exact st.rdN x hx
      crossOld := fun x hx => (Record.cupWrapIn_cross s _ _ _ _ _ x).mpr (.inr (st.crossOld x hx))
      readEq := by rw [hs₃, Record.cupWrapIn_reads]; exact st.readEq
      sdOld := fun κ hκ c₀ => by
        rw [hs₃, Record.cupWrapIn_sideDual_ne s _ _ _ _ _ (by omega) c₀]; exact st.sdOld κ hκ c₀
      iwOld := fun it hit => by rw [hiw₃ it (by omega)]; exact st.iwOld it hit
      fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg)
      others := fun g hg => by rw [hs₃, Record.cupWrapIn_getD_O s _ _ _ _ _ hg]; exact st.others g hg
      darts := by rw [hs₃, Record.cupWrapIn_getD_A s _ _ _ _ _ hfa]; exact st.darts }
  · -- the slots before the cups
    have e1 : Cat.ports s.program (TL₁ ++ fwdItems (Prev ++ pn)) =
        Cat.ports s.program (TL₁ ++ fwdItems Prev) ++ Cat.ports s.program (fwdItems pn) := by
      rw [fwdItems_append]; simp [PlusCatalogue.ports]
    have e2 : ∀ a b : List (ℕ × Bool), Cat.pLen s.program (a ++ b) = Cat.pLen s.program a + Cat.pLen s.program b := by
      intro a b; simp [PlusCatalogue.pLen]
    have e3 : Record.itemSlots Cat s₃ = Record.itemSlots Cat s := rfl
    show Cat.pLen s.program (Cat.ports s.program (TL₁ ++ fwdItems (Prev ++ pn))) = _
    rw [e1, e2, hstl, ← hLY, ← hLM, e3]
    cases lo <;> simp [slLeftSite, itemSlots_append, length_itemSlots_cons] <;> (simp only [hTr, hMv, hrl] at hLM ⊢; omega)
  · -- the words before the cups
    show itemsWord s.program (TL₁ ++ fwdItems (Prev ++ pn)) = _
    rw [fwdItems_append, ← List.append_assoc, itemsWord_append_cc, hswA, hpnw]
    cases lo
    · simp only [slLeftSite, Bool.false_eq_true, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
      rw [hiwL Q₁ (by intro it hit; simp [slLeftRead, hit]), hiwL N₂ (by intro it hit; simp [slLeftRead, hit]),
        hiwL Tr (by intro it hit; simp [slLeftRead, hit]), hiwL Q₂ (by intro it hit; simp [slLeftRead, hit]),
        hiwL A₁ (by intro it hit; simp [slLeftRead, hit]), hiwL Mv (by intro it hit; simp [slLeftRead, hit]),
        hK₁w, hYw]
    · simp only [slLeftSite, ↓reduceIte, List.flatMap_append, List.append_assoc]
      rw [hiwL Q₁ (by intro it hit; simp [slLeftRead, hit]), hiwL A₁ (by intro it hit; simp [slLeftRead, hit]),
        hiwL Mv (by intro it hit; simp [slLeftRead, hit])]
  · -- the words after the cups
    show itemsWord s.program (dualRevItems (Prev ++ pn) ++ TL₂) = _
    rw [dualRevItems_append, List.append_assoc, itemsWord_append_cc, hswB, itemsWord_dualRevItems', hpnw, ← hYw]
    cases lo
    · simp only [slLeftRest, Bool.false_eq_true, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [hK₀w, hiwL B₁ (by intro it hit; simp [slLeftRead, hit]), hiwL Q₃ (by intro it hit; simp [slLeftRead, hit])]
    · simp only [slLeftRest, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      rw [hK₀w, hiwL B₁ (by intro it hit; simp [slLeftRead, hit]), hiwL Q₂ (by intro it hit; simp [slLeftRead, hit]),
        hiwL N₂ (by intro it hit; simp [slLeftRead, hit]), hiwL Tr (by intro it hit; simp [slLeftRead, hit]),
        hiwL Q₃ (by intro it hit; simp [slLeftRead, hit]), hK₁w, hYw]

/-- **The cups of all the trees still to come** keep the runs of the diagram: a row of operations to the record
after the last tree. -/
theorem Record.SlLeftState.run (hI : RunInv K r) (h : SLShape r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hT : Rc.WellTyped K)
    (hWN : ∀ p < Rc.program.length, Rc.program.word p ≠ [])
    (hWL : Cat.WordsListed Rc.program) (hOW : Cat.OldWords Rc.program)
    (hRp : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more)
    (hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {n₁ c₁ : ℕ} (hc₁ : c₁ < n₁)
    (hexL : ∀ j (hj : j < (r.sbLeftPieces d).length), Rc.exprs[n₁ + j]? =
      some ((slNestCups Rc.program (r.sbLeftPieces d) n₁ c₁ (itemsWord Rc.program TL₁).length)[j]'(by
        rw [length_slNestCups]; exact hj)))
    (hx₁ : Record.ExpAt Cat K Rc c₁ x₁ (TL₁ ++ TL₂)) :
    ∀ (fs : List (Bool × RTree)) (ws : WordProgram) (k : ℕ) (Prev : List ℕ) (A₁ B₁ N₂ : List RItem)
      (CrD : List (ℕ × RTree)) (s : Record),
    Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws k Prev A₁ B₁ N₂ CrD →
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ (rs.getLastD s) [] (leftNodes ws fs).2
        (k + (leftNodes ws fs).1.length) (Prev ++ leftPieces ws fs)
        (A₁ ++ ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length) (leftNodes ws fs).1 ++ B₁)
        (N₂ ++ nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) fs
          (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length) (leftNodes ws fs).1)
        (CrD ++ crossCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length)
          (leftNodes ws fs).1)
  | [], ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    refine ⟨[], .singleton s, ?_⟩
    simpa [leftNodes, leftPieces, farCup, nearCup, crossCup] using st
  | f :: fs, ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    by_cases hf : f.1 = true
    · obtain ⟨rs, hch, stf⟩ := Record.SlLeftState.run hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁
        fs ws k Prev A₁ B₁ (N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))) CrD s (st.shaded hf)
      refine ⟨rs, hch, ?_⟩
      have hln : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [hln, leftPieces_cons_shaded ws f fs hf]
      simpa [farCup, nearCup, crossCup, hf, List.append_assoc] using stf
    · have hf' : f.1 = false := by simpa using hf
      have hln : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 ::
          (leftNodes (pushAll ws f.2.contour).2 fs).1, (leftNodes (pushAll ws f.2.contour).2 fs).2) := by
        simp only [leftNodes, hf', Bool.false_eq_true, ↓reduceIte]; rfl
      cases hY : (pushAll ws f.2.contour).1 with
      | none =>
        have hws : (pushAll ws f.2.contour).2 = ws := by rw [pushAll_none_iff ws _ hY]; rfl
        obtain ⟨rs, hch, stf⟩ := Record.SlLeftState.run hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁
          fs ws (k + 1) Prev A₁ B₁ N₂ CrD s (st.empty hf' hY)
        refine ⟨rs, hch, ?_⟩
        have hc : f.2.contour = [] := pushAll_none_iff ws _ hY
        have hri : f.2.ritems = [] := by
          have h1 := RTree.zitems_fst f.2
          have h2 := RTree.zitems_snd f.2
          rw [hc] at h2
          have : f.2.zitems = [] := List.map_eq_nil_iff.mp h2
          rw [this] at h1; exact h1.symm
        rw [hln, hY, leftPieces_cons_left ws f fs hf', hws, hc]
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', hri, pushAllPieces, Nat.add_assoc, Nat.add_comm 1] using stf
      | some Y =>
        obtain ⟨s₃, hL, st₃⟩ := st.cup hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁ hf' hY
        obtain ⟨rs, hch, stf⟩ := Record.SlLeftState.run hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁
          fs _ (k + 1) _ _ _ _ _ s₃ st₃
        refine ⟨s₃ :: rs, .cons_cons hL hch, ?_⟩
        rw [List.getLastD_cons, hln, hY, leftPieces_cons_left ws f fs hf']
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using stf

end Cup

end SymPlGH.Paper.Section14Record
