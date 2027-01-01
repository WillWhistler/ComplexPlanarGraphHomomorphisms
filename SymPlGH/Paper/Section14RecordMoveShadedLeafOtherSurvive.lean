module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherList
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDenotes
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeyed
public import SymPlGH.Paper.Section14RecordMoveM2FacesTrees

/-!
# The legs of the faces away from `W` survive the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

After the move a face of the record other than `W`, carried through the move, is a face of the record after the
move; its items are items of the trees after the move (`shadedLeafOp_itemsOfTrees`), so the legs it reads are legs
of the trees, which are the legs of the state after the move (`SLCase.Valid.denotes_fields`). Hence the faces away
from `W` are matched after the move without further hypotheses: the inner ones by the inner white faces after the
move other than the merged face (`SLCase.Valid.other_faces_match_op`), and the outer face, when `W` is inner, by the
outer face after the move (`SLCase.Valid.other_outer_match_op`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Survive

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
  {lettersO : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The legs read by a face other than `W` after the shaded doubled leaf are legs of the state after the move.** -/
theorem SLCase.Valid.other_survive (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hf : r.graph.slFinal (e y).val = false)
    (ops : KitFormOps K Kt lettersO bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r' : Record} (hop : shadedLeafOpAt ops test scale r (e y).val = some r') :
    ∀ (j : ℕ) (hj : j < r.faces.length), j ≠ faceOf r (r.graph.L (e y).val) →
      ∀ n ∈ readingLegs r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (Record.faceReading (r.slFi (e y).val (r.faces[j]))), n ∈ (k.final Kt).legs := by
  obtain ⟨-, hg, -, hpok, hc⟩ := shadedLeafOp_some ops test scale hop
  rcases hc with ⟨hfin, -⟩ | ⟨-, hvt, hst⟩
  · rw [hf] at hfin; cases hfin
  obtain ⟨-, hlegs, -⟩ := SLCase.Valid.denotes_fields laws hcp h hd hu hrun hcl hp spot hb move hcd ha hf hg hvt
    hst hpok
  intro j hj hjW n hn
  refine hlegs.symm.subset ?_
  rw [← readingLegs_treeItems r' _ (fun t ht => shadedLeafOp_fit ops test scale hrun hop t ht)]
  obtain ⟨it, hit, hn'⟩ := List.mem_flatMap.mp hn
  refine List.mem_flatMap.mpr ⟨it, ?_, hn'⟩
  have hmem : r.slFi (e y).val (r.faces[j]) ∈ r'.faces := by
    obtain ⟨c₀, hfa⟩ := shadedLeafOp_faces ops test scale hop hf
    have hj' : j < r'.faces.length := by rw [hfa, List.length_mapIdx]; exact hj
    have : r'.faces[j] = r.slFi (e y).val (r.faces[j]) := by
      simp only [hfa, List.getElem_mapIdx, hjW, ↓reduceIte]
    rw [← this]; exact List.getElem_mem hj'
  have hall : it ∈ r'.allItems := by
    unfold Record.faceReading at hit
    obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
    exact List.mem_flatMap.mpr ⟨_, hmem, List.mem_flatten.mpr ⟨its, List.mem_reverse.mp hits, hit⟩⟩
  exact shadedLeafOp_itemsOfTrees ops test scale hd hu hrun ha hop it hall

/-- **The inner faces of the record other than `W` after the shaded doubled leaf**: carried through the move, they
match, in some order, the inner white faces of the state after the move other than the merged face (all of them
when `W` is the outer face of the record). -/
theorem SLCase.Valid.other_faces_match_op (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hs : StageInv K letters r)
    (hcl : st.Clean) {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hFsd : r.FormsSound K Kt)
    (ops : KitFormOps K Kt lettersO bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r' : Record} (hop : shadedLeafOpAt ops test scale r (e y).val = some r') (hext : r.Extends r')
    {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ ws₀ : List (WRec k.Dart),
      ws₀.Perm (if faceOf r (r.graph.L (e y).val) = 0 then (k.final Kt).whites else (k.final Kt).whites.tail) ∧
      List.Forall₂ (fun f (w : WRec k.Dart) =>
          FaceMatch K r' (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
            (k.final Kt).frame.dc.entry (k.final Kt).ltr f w.ds w.R ((k.final Kt).frame.dc.reading w.ds))
        ((if faceOf r (r.graph.L (e y).val) = 0 then r.faces.tail
          else r.faces.tail.eraseIdx (faceOf r (r.graph.L (e y).val) - 1)).map (r.slFi (e y).val)) ws₀ := by
  obtain ⟨-, -, -, hpok, -⟩ := shadedLeafOp_some ops test scale hop
  exact SLCase.Valid.other_faces_match laws hcp hK h hd hu hrun hs hcl hp spot hb move hcd ha hf hFsd hext hpok e'
    he' (SLCase.Valid.other_survive laws hcp h hd hu hrun hcl hp spot hb move hcd ha hf ops test scale hop)

/-- **The outer face of the record after the shaded doubled leaf, `W` inner**: carried through the move, it is
matched by the outer face of the state after the move. -/
theorem SLCase.Valid.other_outer_match_op (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hs : StageInv K letters r)
    (hcl : st.Clean) {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hFsd : r.FormsSound K Kt)
    (ops : KitFormOps K Kt lettersO bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r' : Record} (hop : shadedLeafOpAt ops test scale r (e y).val = some r') (hext : r.Extends r')
    {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z)))
    (h0 : 0 < r.faces.length) (hW0 : 0 ≠ faceOf r (r.graph.L (e y).val))
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[0]) ds st.outerMap st.frame.outerReading) :
    (k.final Kt).pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag ds)] ∧
    FaceMatch K r' (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
      (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.slFi (e y).val (r.faces[0]))
      (pullList (k.move₁.cut k.S₀.C).flag ds) (k.final Kt).outerMap (k.final Kt).frame.outerReading := by
  obtain ⟨-, -, -, hpok, -⟩ := shadedLeafOp_some ops test scale hop
  exact SLCase.Valid.other_outer_match laws hcp hK h hd hu hrun hs hcl hp spot hb move hcd ha hf hFsd hext hpok e'
    he' h0 hW0 hm
    (SLCase.Valid.other_survive laws hcp h hd hu hrun hcl hp spot hb move hcd ha hf ops test scale hop 0 h0 hW0)

end Survive

end SymPlGH.Paper.Section14Record
