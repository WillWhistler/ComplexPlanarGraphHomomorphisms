module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxEnds
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxSide
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWReading
public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage

/-!
# The string of the cups of the closed tree of the leaf (Lemma 14.22, proof of Lemma 14.23)

The closed tree of the leaf, read on the program of the move, has the word of the state's closed tree: that of the
root tree `blT` of the leaf and of the graft `blG` at its corner (`SLCase.Valid.leaf_word`). So its contour reads the
letters of the block `blK` and of the new legs `blD₂`, `blD₁` reversed of the graft, and the dual of the contour reads
the letters of the new legs `blC₁` and `blC₂` reversed read by `W` after the move, then the dual of the letters of the
block (`SLCase.Valid.cups_string`): the string `C^∨ V^∨` of the box with its cups.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A tree with the structure of a COPY vertex of two trees that clean like `T` and `G` has the word of `T` then
that of `G`**, `T` without leaves. -/
theorem closed_pair_word (Kt : OpenKit) (s : Bool) {x A S T G : CTree}
    (h : CTree.Merged x (.copy (.cons A (.cons S .nil)))) (hA : A.clean = T.stripMarks.clean) (hT : T.leaves = [])
    (hS : S.clean = G.clean) : x.word (Kt.strand s) = T.word (Kt.strand s) ++ G.word (Kt.strand s) := by
  have hag := h.agrees Kt s
  have hsm : T.stripMarks = T := by
    unfold CTree.stripMarks
    rw [CTree.substAt_of_not_mem _ _ T (by simp [hT]), CTree.substAt_of_not_mem _ _ T (by simp [hT])]
  rw [hsm] at hA
  rw [← hag.2.1]
  have w₁ : A.word (Kt.strand s) = T.word (Kt.strand s) := by
    rw [← CTree.word_clean (Kt.strand s) A, hA, CTree.word_clean]
  have w₂ : S.word (Kt.strand s) = G.word (Kt.strand s) := by
    rw [← CTree.word_clean (Kt.strand s) S, hS, CTree.word_clean]
  simp only [CTree.word, CForest.word, w₁, w₂, List.append_nil]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- The word of the closed tree of the leaf on the shore `L`, after the move. -/
theorem sl_leaf_word_false (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl false)
    (hmk : ¬ S₀.markedP (S₀.blU pl false)) (fresh : BBFresh Kt S₀ pl) :
    ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)).word (Kt.strand false) =
      (pl.blT false).word (Kt.strand false) ++ (S₀.blG pl Kt false).word (Kt.strand false) := by
  have hbR : st.black (S₀.bbRe₂ pl) = true := by rw [← hbl]; exact inv.root_black hmem
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := bl_cyc inv bl
  obtain ⟨A, Sx, hA, hS', -, -, hm⟩ := sl_leaf_x hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw hbR hcyc fresh
  have hTl : (pl.blT false).leaves = [] := bl.leavesU inv hmk
  rw [sl_tu₀_x_keep hrun _ hside]
  exact closed_pair_word Kt false hm hA hTl hS'
/-- The word of the closed tree of the leaf on the shore `R`, after the move. -/
theorem sl_leaf_word_true (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl true)
    (hmk : ¬ S₀.markedP (S₀.blU pl true)) (fresh : BBFresh Kt S₀ pl) :
    ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)).word (Kt.strand true) =
      (pl.blT true).word (Kt.strand true) ++ (S₀.blG pl Kt true).word (Kt.strand true) := by
  have hbR : st.black (S₀.bbRe₁ pl) = true := by rw [← hbl]; exact inv.root_black hmem
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₁ pl)) = S₀.bbRe₁ pl := bl_cyc inv bl
  obtain ⟨A, Sy, hA, hS', -, -, hm⟩ := sl_leaf_y hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw hbR hcyc fresh
  have hTl : (pl.blT true).leaves = [] := bl.leavesU inv hmk
  rw [sl_tu₀_y_keep hrun _ hside]
  exact closed_pair_word Kt true hm hA hTl hS'
/-- **The closed tree of the leaf has the word of the state's closed tree**, on the program after the normal forms and
under the naming after the move. -/
theorem SLCase.Valid.leaf_word {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) :
    ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).word (Kt.strand k.s) =
      (k.pl.blT k.s).word (Kt.strand k.s) ++ (k.S₀.blG k.pl Kt k.s).word (Kt.strand k.s) := by
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hside⟩ := SLCase.Valid.hub_root h hd hu ha
  cases h with
  | lx pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    exact sl_leaf_word_false hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBDCore.toBL move₁.2.1 fresh
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    exact sl_leaf_word_false hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBL move₁.2.1 fresh
  | ly pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    exact sl_leaf_word_true hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toLYCore.toBL move₁.2.1 fresh
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    exact sl_leaf_word_true hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh
  | lyd pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    exact sl_leaf_word_true hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh

/-- **The string of the cups of the closed tree of the leaf** (the string `C^∨ V^∨` of its box with its cups): on the
program of the move, the contour of the closed tree of the leaf before its normal form read backwards against its
nodes reads the letters of the new legs `blC₁` and `blC₂` reversed that `W` reads after the move, then the dual of
the letters of the block `blK`. -/
theorem SLCase.Valid.cups_string {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (laws : KitLaws Kt letters decs) (dat : BLBase k.S₀ k.pl k.s)
    (fresh : BBFresh Kt k.S₀ k.pl) :
    itemsString (r.slProgram (e y).val) (dualList (r.slTu₀ (e y).val).contour) =
      (k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse).map k.S₀.ltr ++
        WordNode.dualWord ((k.S₀.blK k.pl k.s).map k.S₀.ltr) := by
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨hside, -, -⟩ := SLCase.Valid.leaf_closed h hd hu hrun hp spot hb move hcd ha
  set nm' := slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  -- the readout leaves of the closed tree read their strings
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨hroX, hroY⟩ := sl_end_readoutOk hd hu hrun ha he1 (SLCase.Valid.shoreX h)
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have hrw : (r.slTu₀ (e y).val).ReadoutWords (Kt.strand k.s) (r.slProgram (e y).val) nm' := by
    rw [hmore]
    cases hs : k.s
    · rw [hs] at hside
      rw [Record.slTu₀_side_false r _ hside]
      exact RTree.readoutWords_of_ok nm' _ fun o ho => (hroX o ho).2.append more hrun.backward (hroX o ho).1
    · rw [hs] at hside
      rw [Record.slTu₀_side_true r _ hside]
      exact RTree.readoutWords_of_ok nm' _ fun o ho => (hroY o ho).2.append more hrun.backward (hroY o ho).1
  -- the contour reads the word of the state's closed tree
  have hw : itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour =
      (k.S₀.blK k.pl k.s ++ k.pl.blD₂ k.s ++ (k.pl.blD₁ k.s).reverse).map k.S₀.ltr := by
    rw [← RTree.word_toCTree (Kt.strand k.s) _ nm' _ hrw, SLCase.Valid.leaf_word h hd hu hrun hp spot hb move hcd ha,
      (dat.ok_u inv).2.1, (dat.okG inv laws fresh).2.2, OState.legWord, OState.legWord, ← List.map_append,
      dat.legs_closed inv fresh]
  have hdual : itemsString (r.slProgram (e y).val) (dualList (r.slTu₀ (e y).val).contour) =
      WordNode.dualWord (itemsString (r.slProgram (e y).val) (r.slTu₀ (e y).val).contour) :=
    itemsString_dual _ _
  rw [hdual, hw]
  have c₁ := fresh.letters_c₁ k.s
  have c₂ := fresh.letters_c₂ k.s
  simp only [List.map_append, List.map_reverse, WordNode.dualWord, List.reverse_append, List.map_append,
    List.reverse_reverse, List.map_reverse, List.append_assoc]
  rw [c₁, c₂]
  all_goals simp [flipLetter, List.map_map, Function.comp_def, List.map_reverse]

end SymPlGH.Paper.Section14Record
