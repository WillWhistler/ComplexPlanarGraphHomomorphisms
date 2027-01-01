module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassRelistPlain
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapFix
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunsOfAt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The rotated content gets its form, with its runs (Theorem 14.10, `Clearing`; Lemma 14.23)

At a record `s` carrying the content `n = rotate fm.node kk` of a face whose form `fm` was set aside (`WrapGhost`),
the four nodes of the rotation of `fm` across the string of a node `p` and the form of `n` (`Record.wrapFix`) keep
the runs of the diagram and the cover of the faces: the record has the diagram of `s`, the new nodes are covered,
and the node `p` used as a port reaches only letters below the nodes of items. The runs of the map of `fm` against
its node pass through the rotation map to the new form (`Record.rotRunsAt_holds`), so the new form has its runs
(`plusInvCover_wrapFix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The rotated content gets its form and keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_wrapFix
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {s : Record} {fm : BVForm} {n kk p : ℕ} {T₁ T₂ : List Item}
    (hS : StageInv K letters s) (hSS : StageInv K letters (s.wrapFix ops fm n p))
    (hG : WrapGhost K Kt s fm n kk T₁ T₂) (hp : p < s.program.length)
    (hw : s.program.word p = WordNode.dualWord (itemsWord s.program T₁))
    (hnf : ∃ f < s.faces.length, Record.faceContent s f = n)
    (hpR : ∀ q c o, s.program.getD q .empty = .letter c o → ProgReach s.program p q →
      ∃ x ∈ Record.itemNodes s, ProgReach s.program x q)
    (hrs : (s.wrapFix ops fm n p).RotSides)
    (hX : Record.FormAtX Cat K (s.wrapFix ops fm n p) fm.map fm.node)
    (hcodes : (codesAt (Record.nodeTagged Cat K (s.wrapFix ops fm n p) fm.map) 0).Nodup)
    (hT : Record.TgtNodesAt K (s.wrapFix ops fm n p) fm.node)
    (hP : PlusInv Cat K s ∧ FaceCover Cat K s) :
    PlusInv Cat K (s.wrapFix ops fm n p) ∧ FaceCover Cat K (s.wrapFix ops fm n p) := by
  set S := s.wrapFix ops fm n p with hSdef
  set N := s.exprs.length with hN
  set eR := rotSideNode ops true (s.program.word p) p fm.right with heR
  set eL := rotSideNode ops false (s.program.word p) p fm.left with heL
  set eM : ENode := .rotMap N (N + 1) fm.map (s.program.word p).length with heM
  set eS : ENode := .scalar (ops.rotConst fm.right fm.left (s.program.word p)) (N + 2) with heS
  have hwn : wrapNodes ops s fm p = [eR, eL, eM, eS] := rfl
  have hSe : S.exprs = s.exprs ++ [eR, eL, eM, eS] := by rw [← hwn]; rfl
  -- the diagram
  have hlt : ∀ f, Record.faceContent s f < N := by
    intro f
    by_cases hf : f < s.faces.length
    · obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf)
      show (s.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact lt_of_exprLegs_some hl
    · obtain ⟨f₀, hf₀, -⟩ := hnf
      obtain ⟨its, hl, -⟩ := hS.contentItems _ (List.getElem_mem hf₀)
      show (s.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]; show 0 < _
      have := lt_of_exprLegs_some hl; omega
  have hSD : Record.SameDiagram Cat K s S := Record.sameDiagram_grow htr hCat hK hS.backward hS.typed hS.exprsBelow
    hS.exprBackward hP.1.covered rfl hSe rfl rfl rfl hlt
  have hEx : s.Extends S := ⟨⟨[], by simp [hSdef, Record.wrapFix]⟩, ⟨_, hSe⟩⟩
  have hlegs : ∀ f, S.exprLegs K (Record.faceContent S f) = s.exprLegs K (Record.faceContent s f) := fun f =>
    exprLegs_extend (K := K) hK hEx hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ (hlt f)
  have hR := hSD.plusRunInvW hP.1.runs
  have hFC := hSD.face_cover hlegs hP.2
  -- the new nodes are covered
  have hon := hS.programOn p hp
  have hcov : Record.Covered Cat K S := by
    intro e he
    rw [hSe, List.mem_append] at he
    rcases he with he | he
    · exact hP.1.covered e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact rotSideNode_covered ops hrc hp hon true fm.right hG.banks.1
      · exact rotSideNode_covered ops hrc hp hon false fm.left hG.banks.2
      · exact hrc.1
      · trivial
  -- the shared leaves
  have hroots : ∀ e : ENode, e ∈ [eR, eL, eM, eS] → ∀ x ∈ e.portRoots, x = p := by
    intro e he x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [heR] at hx; unfold rotSideNode at hx; split at hx <;> simpa [ENode.portRoots] using hx
    · rw [heL] at hx; unfold rotSideNode at hx; split at hx <;> simpa [ENode.portRoots] using hx
    · simp [heM, ENode.portRoots] at hx
    · simp [heS, ENode.portRoots] at hx
  have hsh : ∀ q, Record.SharedLeaf K S q ↔ Record.SharedLeaf K s q := by
    intro q
    unfold Record.SharedLeaf Record.PortFree
    rw [hSe, List.flatMap_append]
    have hin : Record.itemNodes S = Record.itemNodes s := rfl
    rw [hin]
    show (_ ∧ ∀ x ∈ Record.itemNodes s, ¬ ProgReach s.program x q) ↔ _
    constructor
    · rintro ⟨⟨c, o, h1, h2, h3⟩, h4⟩
      exact ⟨⟨c, o, h1, h2, fun x hx => h3 x (List.mem_append_left _ hx)⟩, h4⟩
    · rintro ⟨⟨c, o, h1, h2, h3⟩, h4⟩
      refine ⟨⟨c, o, h1, h2, fun x hx => ?_⟩, h4⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact h3 x hx
      · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
        rw [hroots e he x hxe]
        intro hRp
        obtain ⟨y, hy, hyR⟩ := hpR q c o h1 hRp
        exact h4 y hy hyR
  -- the old forms
  have hold : ∀ g ∈ s.forms, ∀ f < s.faces.length, Record.faceContent s f = g.node → Record.FormRuns Cat K S g := by
    intro g hg f hf hc
    obtain ⟨src, tgt, hnl, hml⟩ := hS.formItems g hg
    exact Record.formRuns_lift_sep htr hCat hNew hK hS.growInv hP.1.covered hEx hSS.backward hS.exprsBelow
      (fun q _ => hsh q) hcov hSS.belowSep (List.mem_append_left _ hg) (lt_of_exprLegs_some hml)
      (lt_of_exprLegs_some hnl) (hP.1.forms g hg f hf hc)
  -- the new form
  have hX' : Record.ExpOKP Cat K S :=
    ⟨⟨hWL _, hOW _, hSS.typed, hcov⟩, fun q hq _ => Record.flatWord_pos hSp hSS.programOn hSS.wordsNonempty q hq⟩
  have RA : Record.RotRunsAt Cat K S := Record.rotRunsAt_holds hX' htr hrs hnil happ
  have hkk : kk = (s.program.word p).length := by rw [hw, length_dualWord', hG.letters]
  have hnode : S.exprs[n]? = some (.rotate fm.node (s.program.word p).length) := by
    rw [hSe, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hG.node).1, hG.node, hkk]
  have hnlt : n < N := (List.getElem?_eq_some_iff.mp hG.node).1
  have hcn : fm.node < n := by
    have := hS.exprBackward n hnlt
    rw [(List.getElem?_eq_some_iff.mp hG.node).2] at this
    exact this fm.node (by simp [ENode.refs])
  have hml : fm.map < N := hG.sound.2.1
  have hside : ∀ (b : Bool) (o : Option ℕ), (rotSideNode ops b (s.program.word p) p o = .ident p ∨
      ∃ w inv, rotSideNode ops b (s.program.word p) p o = .transport p w inv) := by
    intro b o; cases o
    · exact .inl rfl
    · exact .inr ⟨_, _, rfl⟩
  have g0 : S.exprs[N]? = some eR := by rw [hSe, List.getElem?_append_right (le_refl _)]; simp
  have g1 : S.exprs[N + 1]? = some eL := by
    rw [hSe, List.getElem?_append_right (by omega), show N + 1 - s.exprs.length = 1 by omega]; rfl
  have g2 : S.exprs[N + 2]? = some eM := by
    rw [hSe, List.getElem?_append_right (by omega), show N + 2 - s.exprs.length = 2 by omega]; rfl
  have g3 : S.exprs[N + 3]? = some eS := by
    rw [hSe, List.getElem?_append_right (by omega), show N + 3 - s.exprs.length = 3 by omega]; rfl
  have hnoSh : Record.NoShOcc Cat K S (Record.nodeTagged Cat K S n) := by
    obtain ⟨f, hf, hfc⟩ := hnf
    intro q hq pp x hx
    have hfc' : Record.faceContent S f = n := hfc
    exact hR.sharedNoOcc q (by
      obtain ⟨⟨c, o, h1, -⟩, -⟩ := hq
      by_contra hge
      rw [List.getD_eq_default _ _ (by omega)] at h1; cases h1) hq pp (.content f x) ⟨hf, by rw [hfc']; exact hx⟩
  obtain ⟨hXn, hcodesEq⟩ := RA hnode g3 g2 hcn (by omega) (by omega) (by omega) (by omega)
    (by rw [g0]; rcases hside true fm.right with h | ⟨w, inv, h⟩
        · left; rw [heR, h]
        · right; exact ⟨w, inv, by rw [heR, h]⟩)
    (by rw [g1]; rcases hside false fm.left with h | ⟨w, inv, h⟩
        · left; rw [heL, h]
        · right; exact ⟨w, inv, by rw [heL, h]⟩)
    (tgtNodesAt_map hX hT) hnoSh hX
  have hwf : wrapForm ops s fm n p ∈ S.forms := List.mem_append_right _ (List.mem_singleton_self _)
  have hnew : Record.FormRuns Cat K S (wrapForm ops s fm n p) := by
    obtain ⟨-, back, fwd, bBack, bFwd, NewM, NewC, Xn⟩ := hXn
    have hnd : (codesAt (Record.nodeTagged Cat K S (wrapForm ops s fm n p).map) 0).Nodup := by
      show (codesAt (Record.nodeTagged Cat K S (N + 3)) 0).Nodup
      rw [hcodesEq]; exact hcodes
    exact ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX Xn rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
      (markers_inj_of_codes_nodup hnd) (codesOther_of_belowSep htr hcov hSS.belowSep hwf)⟩
  have hFR : Record.FormsRun Cat K S := by
    intro g hg f hf hc
    rcases List.mem_append.mp hg with hg | hg
    · exact hold g hg f hf hc
    · rw [List.mem_singleton] at hg; subst hg; exact hnew
  exact ⟨⟨hR, hcov, hFR⟩, hFC⟩

end SymPlGH.Paper.Section14Record
