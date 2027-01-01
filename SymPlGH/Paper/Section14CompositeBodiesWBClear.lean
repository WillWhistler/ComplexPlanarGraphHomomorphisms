module

public import SymPlGH.Paper.Section14CompositeBodiesClear
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClearSteps
public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapGhost
public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix

/-!
# The constructions (C1) at the clearing of the unshaded bigon (Theorem 14.10, `Clearing`; Section 14.10,
Lemma 14.43)

The clearing (`Record.wbClearRec`) writes no critical node: cups, chains of cups, the nodes of a rotation set aside,
and the dual of a node. Its new stored forms have maps of the shape: placed cups, a fixed scalar times the map of a
rotation, and, in a pass, the last placed cup of the chain, or, without pieces, the map of the old form of the
content of the face of the corner (`passRec`). That old form is a stored form when every face has one, but for one
content of the shape (`passRec_formShape`): at a plain pass every face has one, by the sound forms of the record
(`passAuto_formShape`), and at a wrapped pass every face but the relisted one, whose content is a rotation
(`relistPlain_formsSoundOff`); a corner on no face reads the form of node `0`, of one disc in every record of the
run (`Record.Node0`). So the clearing grows the record when the records before its two passes have sound forms
(`bGrow_wbClearRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}

/-! ## The clearing of a vertex, for every record -/

private theorem pushNode_grows (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNode ws acc p inv).2 = ws ++ more := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨[], by simp [pushNode]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

mutual
/-- **The program of the bare chains of a tree extends the program.** -/
private theorem RTree.bare_grows : ∀ (t : RTree) (acc : Option ℕ) (s : BState), ∃ more, (t.bare acc s).2.1 = s.1 ++ more
  | .equality .nil, none, s => ⟨[], by simp [RTree.bare]⟩
  | .equality .nil, some P, s => ⟨[], by simp [RTree.bare]⟩
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_grows (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]
    obtain ⟨m₁, h₁⟩ := pushNode_grows s.1 acc p inv
    obtain ⟨m₂, h₂⟩ := RTree.bare_grows c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    exact ⟨m₁ ++ m₂, by rw [h₂]; show (pushNode s.1 acc p inv).2 ++ m₂ = _; rw [h₁, List.append_assoc]⟩
  | .readout _ _ _ _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .readout _ k z _, some P, s => ⟨absorbNodes s.1 P z false, rfl⟩
  | .corner _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .corner _, some P, s => ⟨[], by simp [RTree.bare]⟩

private theorem RForest.bare_grows : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    ∃ more, (cs.bare acc s).2.1 = s.1 ++ more
  | .nil, _, s => ⟨[], by simp [RForest.bare]⟩
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    obtain ⟨m₁, h₁⟩ := RTree.bare_grows t acc s
    obtain ⟨m₂, h₂⟩ := RForest.bare_grows rest acc (t.bare acc s).2
    exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩
end


/-- **The clearing of a vertex grows every record.** -/
theorem bGrow_clearVertex' (r : Record) (x : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact Record.BGrow.refl r
  next ρ ch gp ws hcd =>
  obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some hcd
  obtain ⟨more, hm⟩ : ∃ more, ws = r.program ++ more := by
    rw [hws]; exact RTree.bare_grows _ _ _
  obtain ⟨⟨l, el, sl⟩, g⟩ := clearFaces_bgrow (Cat := Cat) (c := c) r ws x (splitCorners (chainToks ch gp)) r.faces
    (r.exprs, r.forms)
  have hx : r.Extends { r with
      vertexTrees := r.vertexTrees.set (r.hubIndex x)
        (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
      stretches := appendStretch r.stretches (r.graph.R x)
        ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
      faces := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).1
      program := ws
      exprs := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1
      forms := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.2 } :=
    ⟨⟨more, hm⟩, ⟨l, el⟩⟩
  refine ⟨hx, fun hF gm hgm => ?_, fun Rf hR _ => bCritOK_of_none el hR sl⟩
  have h0 : ∀ g ∈ (r.exprs, r.forms).2,
      Record.MapShape Cat c ({ r with exprs := (r.exprs, r.forms).1, program := ws } : Record) g.map :=
    fun g hg => (hF g hg).extend ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩
  exact (g h0 gm hgm).extend ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

/-! ## A pass -/

/-- **Every face has a stored form, but for one content** `cc`. -/
def Record.FacesFormedOff (r : Record) (cc : ℕ) : Prop :=
  ∀ f ∈ r.faces, f.2.2 ≠ cc → ∃ g ∈ r.forms, g.node = f.2.2

/-- **A pass grows the record**, when every face has a stored form but for one content of the shape, and node `0`
has the shape. -/
theorem bGrow_passRec {r : Record} {cc : ℕ} (hFF : Record.FacesFormedOff r cc) (hcc : Record.MapShape Cat c r cc)
    (h0 : Record.MapShape Cat c r 0) (k : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact Record.BGrow.refl r
  obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.stretchOf (r.graph.L k)))
  obtain ⟨m₂, h₂⟩ := Record.passCrossing_grow (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).1
    (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).2 r.keyBound
    ((r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id)
  generalize hcf : (r.faces.find? fun f => decide (k ∈ f.1)).getD ([], [], 0) = cupFace
  generalize hfm : (r.forms.find? fun fm => fm.node == cupFace.2.2).getD ⟨cupFace.2.2, none, none, cupFace.2.2⟩ = form
  generalize hws : (passCrossing (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).1
    (writePieces r.program (intervalPieces (r.stretchOf (r.graph.L k)))).2 r.keyBound
    ((r.vertexTrees.map fun v => v.2.cornerCrossing (r.graph.cornerNames.getD k 0)).findSome? id)).1 = ws at h₂
  generalize hpn : pieceNodes r.program (intervalPieces (r.stretchOf (r.graph.L k))) = pn
  set C₁ := cupChain ws pn cupFace.2.2 _ r.exprs.length
  set C₂ := cupChain ws pn form.map _ (r.exprs.length + pn.length)
  -- the record after the pass, named by its parts
  refine ⟨⟨⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩, ⟨C₁ ++ C₂, List.append_assoc _ _ _⟩⟩, ?_, ?_⟩
  · intro hF g hg
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hg
    have hx : r.Extends ({ r with program := ws, exprs := r.exprs ++ C₁ ++ C₂ } : Record) :=
      ⟨⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩, ⟨C₁ ++ C₂, List.append_assoc _ _ _⟩⟩
    refine Record.MapShape.extend (r := ({ r with program := ws, exprs := r.exprs ++ C₁ ++ C₂ } : Record)) ?_ ?_
    · exact ⟨⟨[], by simp [hws]⟩, ⟨[], by simp⟩⟩
    rcases hg with ⟨hg, -⟩ | rfl
    · exact (hF g hg).extend hx
    · show Record.MapShape Cat c ({ r with program := ws, exprs := r.exprs ++ C₁ ++ C₂ } : Record)
        (cupChainTop pn form.map (r.exprs.length + pn.length))
      by_cases hp0 : pn = []
      · have e : cupChainTop pn form.map (r.exprs.length + pn.length) = form.map := by simp [cupChainTop, hp0]
        rw [e]
        refine Record.MapShape.extend hx ?_
        rcases hfd : r.forms.find? (fun fm => fm.node == cupFace.2.2) with _ | fm
        · rw [hfd] at hfm
          simp only [Option.getD_none] at hfm
          subst hfm
          show Record.MapShape Cat c r cupFace.2.2
          rcases hff : r.faces.find? (fun f => decide (k ∈ f.1)) with _ | f
          · rw [hff] at hcf; simp only [Option.getD_none] at hcf; subst hcf; exact h0
          · rw [hff] at hcf; simp only [Option.getD_some] at hcf; subst hcf
            by_cases hne : f.2.2 = cc
            · rw [hne]; exact hcc
            · obtain ⟨g, hg, hgn⟩ := hFF f (List.mem_of_find?_eq_some hff) hne
              rw [List.find?_eq_none] at hfd
              exact absurd (by simp [hgn]) (hfd g hg)
        · rw [hfd] at hfm
          simp only [Option.getD_some] at hfm
          subst hfm
          exact hF fm (List.mem_of_find?_eq_some hfd)
      · have hL : 0 < pn.length := List.length_pos_iff.mpr hp0
        have hk : pn.length - 1 < C₂.length := by simp only [C₂, length_cupChain]; omega
        have e1 : (r.exprs ++ C₁ ++ C₂)[r.exprs.length + pn.length + (pn.length - 1)]? = some (C₂[pn.length - 1]'hk) := by
          rw [List.getElem?_append_right (by simp [C₁, length_cupChain] <;> omega)]
          simp only [List.length_append, C₁, length_cupChain]
          rw [show r.exprs.length + pn.length + (pn.length - 1) - (r.exprs.length + pn.length) = pn.length - 1 by omega]
          exact List.getElem?_eq_getElem hk
        simp only [C₂] at e1
        rw [getElem_cupChain] at e1
        have e : cupChainTop pn form.map (r.exprs.length + pn.length) = r.exprs.length + pn.length + (pn.length - 1) := by
          simp [cupChainTop, hp0]; omega
        rw [e]
        exact .one e1 trivial
  · intro Rf hR _
    refine bCritOK_of_none (L := C₁ ++ C₂) (List.append_assoc _ _ _) hR fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · exact cupChain_not_bcritical _ _ _ _ _ e he
    · exact cupChain_not_bcritical _ _ _ _ _ e he

/-! ## Listings and the rotated content set aside -/

theorem bGrow_relistPlain (r : Record) (fi j : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.relistPlain fi j) := by
  have hn : (r.relistPlain fi j).exprs = r.exprs ++ [r.relistNode fi j] := rfl
  have hx : r.Extends (r.relistPlain fi j) := ⟨⟨[], by simp [Record.relistPlain]⟩, ⟨_, hn⟩⟩
  refine ⟨hx, formShape_of_forms hx fun g hg => Or.inl (List.mem_of_mem_filter hg),
    fun Rf hR _ => bCritOK_of_none hn hR fun e he => ?_⟩
  simp only [List.mem_singleton] at he
  subst he; simp [Record.relistNode, ENode.BCritical]

theorem bGrow_relistKeep (r : Record) (fi j : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.relistKeep fi j) :=
  bGrow_of_same ⟨[], by simp [Record.relistKeep]⟩ rfl rfl

theorem bGrow_pushWords (s : Record) (more : WordProgram) : Record.BGrow Cat leg K Dc Bc Lc c s (s.pushWords more) :=
  bGrow_of_same ⟨more, rfl⟩ rfl rfl

section Ops

variable {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotated content set aside gets its form**: the map is a fixed scalar times the map of the rotation. -/
theorem bGrow_wrapFix (s : Record) (fm : BVForm) (n p : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.wrapFix ops fm n p) := by
  have hn : (s.wrapFix ops fm n p).exprs = s.exprs ++ wrapNodes ops s fm p := rfl
  have hx : s.Extends (s.wrapFix ops fm n p) := ⟨⟨[], by simp [Record.wrapFix]⟩, ⟨_, hn⟩⟩
  have hw : wrapNodes ops s fm p = [rotSideNode ops true (s.program.word p) p fm.right,
      rotSideNode ops false (s.program.word p) p fm.left, .rotMap s.exprs.length (s.exprs.length + 1) fm.map
        (s.program.word p).length,
      .scalar (ops.rotConst fm.right fm.left (s.program.word p)) (s.exprs.length + 2)] := rfl
  refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR _ => bCritOK_of_none hn hR fun e he => ?_⟩
  · simp only [Record.wrapFix, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact Or.inl hg
    · right
      rw [hw] at hn
      have a2 := at_new hn (extends_refl _) (i := 2) (by simp)
      have a3 := at_new hn (extends_refl _) (i := 3) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a2 a3
      exact show Record.MapShape Cat c _ (s.exprs.length + 3) from .scalar a3 (by omega) (.one a2 trivial)
  · exact rotateNodes_not_bcritical ops s fm p _ e (List.mem_of_mem_take he)

variable (hK : K.DetachedLocal)
include hK

/-- **The wrapped pass grows the record**, from a record with sound forms whose disk face is a face. -/
theorem bGrow_wrapPassRec {r : Record} (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {fi : ℕ}
    (hfi : fi < r.faces.length) (h0 : Record.MapShape Cat c r 0) (k : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c r (r.wrapPassRec k fi ops) := by
  unfold Record.wrapPassRec
  have hOff := relistPlain_formsSoundOff (j := r.wrapJ fi) hS hK hfi hF
  have g₁ := bGrow_relistPlain (Cat := Cat) (leg := leg) (K := K) (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := c) r fi
    (r.wrapJ fi)
  have hcc : Record.MapShape Cat c (r.relistPlain fi (r.wrapJ fi)) r.exprs.length :=
    .one (e := r.relistNode fi (r.wrapJ fi)) (by simp [Record.relistPlain]) trivial
  have g₂ : Record.BGrow Cat leg K Dc Bc Lc c r (r.wrapMid k fi) :=
    g₁.trans (bGrow_passRec (fun f hf hne => hOff.2 f hf hne) hcc (h0.extend g₁.ext) k)
  exact (g₂.trans (bGrow_pushWords _ _)).trans (bGrow_wrapFix ops _ _ _ _)

/-- **A pass at the face of `i` grows the record**, from a record with sound forms whose disk face is a face. -/
theorem bGrow_passAuto {r : Record} (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {i : ℕ}
    (hfi : r.diskIdx i < r.faces.length) (h0 : Record.MapShape Cat c r 0) (k : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact bGrow_passRec (cc := 0) (fun f hf _ => ((formsSound_iff K Kt r).mp hF).2 f hf) h0 h0 k
  · exact bGrow_wrapPassRec ops hK hS hF hfi h0 k

omit hK in
theorem bGrow_relistAuto (r : Record) (fi j : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact bGrow_relistKeep r fi j
  · unfold Record.relistFix
    exact ((bGrow_relistPlain r fi j).trans (bGrow_pushWords _ _)).trans (bGrow_wrapFix ops _ _ _ _)

theorem bGrow_wbPassFirst {s : Record} (hS : StageInv K letters s) (hF : s.FormsSound K Kt) {i : ℕ}
    (hfi : s.diskIdx i < s.faces.length) (h0 : Record.MapShape Cat c s 0) (k : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  split
  · exact Record.BGrow.refl s
  · exact bGrow_passAuto ops hK hS hF hfi h0 k

theorem bGrow_wbPassLast {s : Record} (hS : StageInv K letters s) (hF : s.FormsSound K Kt) {i : ℕ}
    (hfi : s.diskIdx i < s.faces.length) (h0 : Record.MapShape Cat c s 0) (k : ℕ) :
    Record.BGrow Cat leg K Dc Bc Lc c s (s.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  split
  · split
    · exact Record.BGrow.refl s
    · exact bGrow_relistAuto ops s _ _
  · exact bGrow_passAuto ops hK hS hF hfi h0 k

omit hK in
theorem bGrow_flipStem (r : Record) (j : ℕ) : Record.BGrow Cat leg K Dc Bc Lc c r (r.flipStem j) := by
  unfold Record.flipStem
  split
  · exact bGrow_of_same ⟨_, rfl⟩ rfl rfl
  · exact Record.BGrow.refl r

/-- **The clearing of the unshaded bigon grows the record**, when the record after the two clearings of vertices and
the record after the first pass have sound forms and their disk faces are faces, and node `0` has the shape. -/
theorem bGrow_wbClearRec {r : Record} {i : ℕ} (h0 : Record.MapShape Cat c r 0)
    (hS₂ : StageInv K letters ((r.clearVertex i).clearVertex (r.graph.F i)))
    (hF₂ : ((r.clearVertex i).clearVertex (r.graph.F i)).FormsSound K Kt)
    (hfi₂ : ((r.clearVertex i).clearVertex (r.graph.F i)).diskIdx i <
      ((r.clearVertex i).clearVertex (r.graph.F i)).faces.length)
    (hS₃ : StageInv K letters (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i))
    (hF₃ : (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).FormsSound
      K Kt)
    (hfi₃ : (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).diskIdx i <
      (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).faces.length) :
    Record.BGrow Cat leg K Dc Bc Lc c r (Record.wbClearRec ops r i) := by
  unfold Record.wbClearRec
  have g₂ : Record.BGrow Cat leg K Dc Bc Lc c r ((r.clearVertex i).clearVertex (r.graph.F i)) :=
    (bGrow_clearVertex' r i).trans (bGrow_clearVertex' _ _)
  have g₃ := g₂.trans (bGrow_wbPassFirst ops hK hS₂ hF₂ hfi₂ (h0.extend g₂.ext) (r.graph.Linv (r.graph.R i)))
  exact (g₃.trans (bGrow_wbPassLast ops hK hS₃ hF₃ hfi₃ (h0.extend g₃.ext) (r.graph.Linv (r.graph.Linv i)))).trans
    (bGrow_flipStem _ _)

end Ops

end SymPlGH.Paper.Section14Composite
