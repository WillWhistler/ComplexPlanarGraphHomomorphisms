module

public import SymPlGH.Paper.Section14RecordPlusRunsClosedPorts
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCover
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# The ports of the contents of the faces of the entrance (Lemma 14.40, the occurrences)

Every content of a face of the entrance with forms ends in closings: a pair of sectors ends in the closing of its
second sector, a face juxtaposes its pairs, the first face carries the fixed scalars, and a face of fewer than two
darts is a box without target (`entrance_closedOut`). So the target of every content reads its ports by identity
leaves, and every occurrence of a node in a port of the target stands at an occurrence of the diagram at the letters
of the target: the entrance has `FaceCover` (`entrance_faceCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## The steps -/

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem closeStep_closedOut (i p : ℕ) (rf : Record × BVForm) :
    ClosedOut (closeStep i p rf).1.exprs (closeStep i p rf).2.node := by
  refine .close (a := rf.2.node) (n := i) (p := p) ?_
  show (rf.1.pushExprs [ENode.close rf.2.map i p, ENode.close rf.2.node i p]).exprs[rf.1.exprs.length + 1]? = _
  rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega)]
  simp

theorem scalarStep_closedOut (c : ℕ) {rf : Record × BVForm} (h : ClosedOut rf.1.exprs rf.2.node) :
    ClosedOut (scalarStep c rf).1.exprs (scalarStep c rf).2.node := by
  have e : (scalarStep c rf).1.exprs = rf.1.exprs ++ [ENode.scalar c rf.2.map, ENode.scalar c rf.2.node] :=
    Record.pushExprs_exprs _ _
  refine .scalar (c := c) (a := rf.2.node) ?_ ?_
  · show (scalarStep c rf).1.exprs[rf.1.exprs.length + 1]? = _
    rw [e, List.getElem?_append_right (by omega)]
    simp
  · rw [e]; exact h.append _

theorem boxStep_nil_closedOut (R Lo : Option ℕ) (tag t : ℕ) (r : Record) :
    ClosedOut (boxStep banks base₀ R Lo tag t [] r).1.exprs (boxStep banks base₀ R Lo tag t [] r).2.node := by
  refine .box (t := t) (s := []) ?_
  show (r.pushExprs [ENode.fixedMap tag (bankNodes banks base₀ R Lo) [], ENode.fixed t [] []]).exprs[
    r.exprs.length + 1]? = _
  rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega)]
  simp

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem juxtStep_closedOut (f₁ : BVForm) {rf : Record × BVForm} (h₁ : ClosedOut rf.1.exprs f₁.node)
    (h₂ : ClosedOut rf.1.exprs rf.2.node) :
    ClosedOut (juxtStep banks base₀ ops f₁ rf).1.exprs (juxtStep banks base₀ ops f₁ rf).2.node := by
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2, Record.pushExprs_exprs]
  refine .juxt (a := f₁.node) (b := rf.2.node) ?_ (h₁.append _) (h₂.append _)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp

theorem scalarsStep_closedOut : ∀ (cs : List ℕ) (rf : Record × BVForm), ClosedOut rf.1.exprs rf.2.node →
    ClosedOut (scalarsStep cs rf).1.exprs (scalarsStep cs rf).2.node
  | [], _, h => h
  | c :: cs, rf, h => by
    have := scalarsStep_closedOut cs (scalarStep c rf) (scalarStep_closedOut c h)
    simpa [scalarsStep] using this

end Steps

/-! ## The contents of the faces -/

section Instance

variable {P : PlusData} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem pairStep_closedOut (dR dL : Fin (board D x).dartCount) (r : Record) :
    ClosedOut (pairStep C x wt ops B banks dR dL r).1.exprs (pairStep C x wt ops B banks dR dL r).2.node :=
  closeStep_closedOut _ _ _

theorem pairsRest_closedOut : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    ClosedOut rf.1.exprs rf.2.node →
    ClosedOut (pairsRest C x wt ops B banks l rf).1.exprs (pairsRest C x wt ops B banks l rf).2.node
  | dR :: dL :: l, rf, h => by
    simp only [pairsRest]
    exact pairsRest_closedOut l _ (juxtStep_closedOut banks (bankBase C x wt) ops rf.2
      (h.ext (pairStep_val C x wt K ops B banks dR dL rf.1).1.1) (pairStep_closedOut C x wt ops B banks dR dL rf.1))
  | [], _, h => h
  | [_], _, h => h

theorem faceStep_closedOut (d : Fin (board D x).dartCount) (r : Record) :
    ClosedOut (faceStep C x wt ops B banks d r).1.exprs (faceStep C x wt ops B banks d r).2.node := by
  unfold faceStep
  split
  · exact pairsRest_closedOut C x wt ops B banks _ _ (pairStep_closedOut C x wt ops B banks _ _ r)
  · exact boxStep_nil_closedOut banks _ _ _ _ _ r

theorem facesStep_closedOut : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    ∀ fc ∈ (facesStep C x wt ops B banks first ds r).2.1,
      ClosedOut (facesStep C x wt ops B banks first ds r).1.exprs fc.2.2
  | _, [], r => by simp [facesStep]
  | first, d :: ds, r => by
    intro fc hfc
    have hrf : ClosedOut (if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r).1.exprs
        (if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
          else faceStep C x wt ops B banks d r).2.node := by
      split
      · exact scalarsStep_closedOut _ _ (faceStep_closedOut C x wt ops B banks d r)
      · exact faceStep_closedOut C x wt ops B banks d r
    simp only [facesStep, List.mem_cons] at hfc ⊢
    rcases hfc with rfl | hfc
    · exact hrf.ext (facesStep_ext C x wt ops B banks false ds _)
    · exact facesStep_closedOut false ds _ fc hfc

/-- **Every content of a face of the entrance ends in closings.** -/
theorem entrance_closedOut {f : ℕ} (hf : f < (entranceWithForms C x wt ops B banks).faces.length) :
    ClosedOut (entranceWithForms C x wt ops B banks).exprs
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) := by
  unfold Record.faceContent
  rw [List.getD_eq_getElem _ _ hf]
  exact facesStep_closedOut C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks) _
    (List.getElem_mem hf)

variable (Cat : PlusCatalogue P)

/-- **The entrance covers the ports of the contents of its faces** (`FaceCover`): every occurrence in a port of the
target of a content stands at an occurrence of the diagram at the letters of the target. -/
theorem entrance_faceCover (hC : EntranceClassWires C)
    (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) :
    FaceCover Cat K (entranceWithForms C x wt ops B banks) := by
  intro f hf t ht
  have h1 := entranceWithForms_faces_is (Cat := Cat) (K := K) C x wt ops B banks hC hcov
  have h2 := ewf_faceShape C x wt ops B banks (K := K)
  obtain ⟨hlt, hsh⟩ := forall₂_get h2 f hf
  obtain ⟨hlt1, hn⟩ := forall₂_get h1 f hf
  obtain ⟨-, hl, -, c, hc, hs⟩ := hn
  have he : Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) = c := by
    unfold Record.nodeTagged Record.faceContent
    unfold EL at hc
    rw [show ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)) =
      (entranceWithForms C x wt ops B banks).faces.getD f default from rfl, hc]
    rfl
  have hc' : EL Cat K ((entranceWithForms C x wt ops B banks).exprLegs K) (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) = some c := hc
  have hpo := (entrance_closedOut C x wt ops B banks hf).portsOut Cat K c hc' [] t ht
  have hS : (Record.readingSlots Cat (entranceWithForms C x wt ops B banks) f).length =
      Cat.pLen (entranceWithForms C x wt ops B banks).program
        (Cat.ports (entranceWithForms C x wt ops B banks).program t) := by
    rw [face_len C x wt ops B banks Cat (List.getElem_mem hlt) hsh, ← (hpo 0).1, length_tgtL, (hs 0).1]
  rw [← he] at hpo
  exact slotOcc_of_portsOut hf hS hpo

end Instance

end SymPlGH.Paper.Section14Record
