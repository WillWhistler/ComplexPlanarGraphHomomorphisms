module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPush
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundSteps

/-!
# The rotated content gets its form (proof of Theorem 14.10, `Clearing`)

After a change of listing the content `n` of the relisted face is the old content rotated by the letters `P` of the
items read first, with no stored form; the form `fm` of the old content was set aside (`WrapGhost`). Across a node
`p` of the program with the string `P^∨`, the four nodes of the rotation of `fm` (the transports of its two sides, the
snake of its map and the fixed scalar times the snake, `rotateNodes` without its last node) give the map of a sound
form of `n` (`Record.wrapFix`): `n` is already the rotated node. The record keeps the invariants between the stages
and its forms are sound (`wrapFix_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The form of the rotated content `n`: the wires of `fm` carried across the string of `p`, the new map. -/
def wrapForm (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (s : Record) (fm : BVForm) (n p : ℕ) : BVForm :=
  ⟨n, (rotateForm ops s fm p).right, (rotateForm ops s fm p).left, (rotateForm ops s fm p).map⟩

/-- The four nodes of the rotation of the form `fm` across the string of `p`, without the rotated node. -/
def wrapNodes (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (s : Record) (fm : BVForm) (p : ℕ) : List ENode :=
  (rotateNodes ops s fm p (s.program.word p).length).take 4

/-- **The rotated content `n` gets its form**: the four nodes of the rotation of the form `fm` set aside, across the
string of the node `p`, and the form of `n` with the new map. -/
def Record.wrapFix (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (s : Record) (fm : BVForm) (n p : ℕ) : Record :=
  { s with exprs := s.exprs ++ wrapNodes ops s fm p, forms := s.forms ++ [wrapForm ops s fm n p] }

/-- The record carrying only the form set aside, as the content of its one face (the place of `Record.rotFace`). -/
def Record.ghostRec (s : Record) (fm : BVForm) : Record :=
  { s with faces := [([], [], fm.node)], forms := [fm] }

section Fix

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {s : Record} {fm : BVForm} {n kk p : ℕ} {T₁ T₂ : List Item}

theorem rotSideNode_refs_wb (b : Bool) (Q : Word) (q : ℕ) (o : Option ℕ) : (rotSideNode ops b Q q o).refs = [] := by
  cases o <;> rfl

theorem rotSideNode_argRefs_wb (b : Bool) (Q : Word) (q : ℕ) (o : Option ℕ) :
    (rotSideNode ops b Q q o).argRefs = [] := by
  cases o <;> rfl

theorem rotSideNode_mapRefs_wb (b : Bool) (Q : Word) (q : ℕ) (o : Option ℕ) :
    (rotSideNode ops b Q q o).mapRefs = [] := by
  cases o <;> rfl

/-- **The rotated content gets a sound form, and the invariants between the stages are kept.** -/
theorem wrapFix_spec (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hS : StageInv K letters s) (hK : K.DetachedLocal) (hF : s.FormsSoundOff K Kt n)
    (hG : WrapGhost K Kt s fm n kk T₁ T₂) (hp : p < s.program.length)
    (hw : s.program.word p = WordNode.dualWord (itemsWord s.program T₁)) :
    StageInv K letters (s.wrapFix ops fm n p) ∧ (s.wrapFix ops fm n p).FormsSound K Kt := by
  set n₀ := s.exprs.length with hn₀
  set P := itemsWord s.program T₁ with hP
  have hk : (s.program.word p).length = P.length := by rw [hw, length_dualWord']
  have hnl : fm.node < n₀ := hG.sound.1
  have hml : fm.map < n₀ := hG.sound.2.1
  have hnlt : n < n₀ := (List.getElem?_eq_some_iff.mp hG.node).1
  set eR := rotSideNode ops true (s.program.word p) p fm.right with heR
  set eL := rotSideNode ops false (s.program.word p) p fm.left with heL
  set eM : ENode := .rotMap n₀ (n₀ + 1) fm.map (s.program.word p).length with heM
  set eS : ENode := .scalar (ops.rotConst fm.right fm.left (s.program.word p)) (n₀ + 2) with heS
  set eT : ENode := .rotate fm.node (s.program.word p).length with heT
  have hrn : rotateNodes ops s fm p (s.program.word p).length = [eR, eL, eM, eS] ++ [eT] := rfl
  have hwn : wrapNodes ops s fm p = [eR, eL, eM, eS] := rfl
  set F := s.wrapFix ops fm n p with hFdef
  have hFe : F.exprs = s.exprs ++ [eR, eL, eM, eS] := by rw [hFdef, Record.wrapFix, hwn]
  have hFp : F.program = s.program := rfl
  have hFf : F.faces = s.faces := rfl
  have hFm : F.forms = s.forms ++ [wrapForm ops s fm n p] := rfl
  have hFl : F.exprs.length = n₀ + 4 := by rw [hFe]; simp [hn₀]
  have hext : s.Extends F := ⟨⟨[], by rw [hFp, List.append_nil]⟩, ⟨_, hFe⟩⟩
  have hO : OldExprs K s := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hvold : ∀ i < n₀, nodeValue K F i = nodeValue K s i := fun i hi =>
    nodeValue_extend hK hext hS.backward hS.exprsBelow i hi
  have hlold : ∀ i < n₀, F.exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) i hi
  -- the rotation at the record carrying only the form
  set G := s.ghostRec fm with hGdef
  have hfoG : G.formOfNode (G.contentOf 0) = some fm := by
    simp [hGdef, Record.ghostRec, Record.formOfNode, Record.contentOf]
  have hOG : OldExprs K G := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hfG : G.FormSoundAt K Kt fm := hG.sound
  have hpon : MagicBlocks.OnWord letters (s.program.word p) := hS.programOn p hp
  have hpne : (s.program.word p) ≠ [] := hS.wordsNonempty p hp
  obtain ⟨S, hmS⟩ := hG.mapLegs
  have hw' : itemsWord G.program T₁ = WordNode.dualWord (G.program.word p) := by
    show P = WordNode.dualWord (s.program.word p)
    rw [hw, dualWord_dualWord]
  obtain ⟨hR, hL⟩ := hG.banks
  obtain ⟨hty0, hl4, ⟨S', hl3⟩, hET⟩ :=
    rotFace_typed ops hrot M hOG hfoG hfG hR hL hp hpne hpon hG.nodeLegs hmS hw' hG.ne
  have hvc : (nodeValue K G fm.node).tgt = P ++ itemsWord s.program T₂ := by
    obtain ⟨src, tgt, he, -, ht, -⟩ := hS.typed fm.node hnl
    rw [hG.nodeLegs] at he; cases he
    show (nodeValue K s fm.node).tgt = _
    rw [← ht, itemsWord_app]
  have hvm : (nodeValue K G fm.map).tgt = P ++ itemsWord s.program T₂ := by
    obtain ⟨src, tgt, he, -, ht, -⟩ := hS.typed fm.map hml
    rw [hmS] at he; cases he
    show (nodeValue K s fm.map).tgt = _
    rw [← ht, itemsWord_app]
  have hp' : G.program.word p = WordNode.dualWord P := hw
  have spec := Record.rotFace_spec hdim PL ops M (r := G) (by simp [hGdef, Record.ghostRec]) hfoG
    (by simp [hGdef, Record.ghostRec]) (by intro h hh; simp [hGdef, Record.ghostRec] at hh; subst hh; exact hnl)
    hfG hR hL hp' hpon hvc hvm
  rw [← hk] at spec
  obtain ⟨-, -, hsoundR, hval4, -, hexR, hprR, -, -, hgenR⟩ := spec
  set RG := G.rotFace ops 0 p (s.program.word p).length with hRG
  have hRGe : RG.exprs = s.exprs ++ ([eR, eL, eM, eS] ++ [eT]) := by rw [hexR, ← hrn]; rfl
  -- the nodes of `F` are those of `RG` before its last
  have hvF : ∀ i < n₀ + 4, nodeValue K F i = nodeValue K RG i := by
    intro i hi
    rw [nodeValue_eq_of K (r := s.pushExprs [eR, eL, eM, eS]) (by rw [Record.pushExprs_program]; exact hFp)
        (by rw [Record.pushExprs_exprs, hFe]),
      nodeValue_eq_of K (r' := RG) (r := s.pushExprs ([eR, eL, eM, eS] ++ [eT])) (by rw [Record.pushExprs_program, hprR]; rfl)
        (by rw [Record.pushExprs_exprs, hRGe]),
      nodeValue_pushExprs_prefix K s _ _ (by simpa using hi)]
  have hlF : ∀ i < n₀ + 4, F.exprLegs K i = RG.exprLegs K i := by
    intro i hi
    rw [exprLegs_eq_of K (r := s.pushExprs [eR, eL, eM, eS]) (by rw [Record.pushExprs_program]; exact hFp)
        (by rw [Record.pushExprs_exprs, hFe]),
      exprLegs_eq_of K (r' := RG) (r := s.pushExprs ([eR, eL, eM, eS] ++ [eT])) (by rw [Record.pushExprs_program, hprR]; rfl)
        (by rw [Record.pushExprs_exprs, hRGe]),
      exprLegs_pushExprs_prefix K s _ _ (by simpa using hi)]
  -- the node `n` and the new form
  have hkk : kk = (s.program.word p).length := by rw [← hG.letters, hk]
  obtain ⟨hnl', hgn⟩ := List.getElem_of_getElem? hG.node
  have hnode_lt : fm.node < n := by
    have h := hS.exprBackward n hnlt fm.node
    rw [hgn] at h
    exact h (by simp [ENode.refs])
  have hvn : nodeValue K s n = NVal.rotateOut kk (nodeValue K s fm.node) := by
    rw [nodeValue_eq K s n hnlt, hgn]
    simp only [ENode.value, if_pos hnode_lt]
  have hval4' : nodeValue K RG (n₀ + 4) = nodeValue K F n := by
    have hval4'' : nodeValue K RG (n₀ + 4) =
        NVal.rotateOut (s.program.word p).length (nodeValue K s fm.node) := hval4
    rw [hvold n hnlt, hvn, hval4'', hkk]
  set wf := wrapForm ops s fm n p with hwf
  have hwfm : wf.map = n₀ + 3 := rfl
  have hwfn : wf.node = n := rfl
  have hsoundF : F.FormSoundAt K Kt wf := by
    obtain ⟨-, -, h3, h4⟩ := hsoundR
    refine ⟨by rw [hFl]; omega, by rw [hFl, hwfm]; omega, ?_, ?_⟩
    · rw [hwfm, hvF _ (by omega)]; exact h3
    · rw [hwfm, hwfn, ← hval4', hvF (n₀ + 3) (by omega)]; exact h4
  -- the references
  have hargF : F.exprs.flatMap ENode.argRefs = s.exprs.flatMap ENode.argRefs ++ [n₀, n₀ + 1, fm.map, n₀ + 2] := by
    rw [hFe, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, heR, heL, rotSideNode_argRefs_wb]
    simp [heM, heS, ENode.argRefs, ENode.refs]
  have hmapF : F.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
    rw [hFe, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, heR, heL, rotSideNode_mapRefs_wb]
    simp [heM, heS, ENode.mapRefs]
  have hrefF : F.exprs.flatMap ENode.refs = s.exprs.flatMap ENode.refs ++ [n₀, n₀ + 1, fm.map, n₀ + 2] := by
    rw [hFe, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, heR, heL, rotSideNode_refs_wb]
    simp [heM, heS, ENode.refs]
  have hcont : ∀ f ∈ s.faces, f.2.2 < n₀ := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  have hcfree : ∀ f ∈ s.faces, f.2.2 ∉ s.exprs.flatMap ENode.refs := hS.contentsFree.2
  -- the nodes below
  have hgetF : ∀ t (ht : t < 4), F.exprs[n₀ + t]? = [eR, eL, eM, eS][t]? := by
    intro t ht; rw [hFe, List.getElem?_append_right (by omega)]; simp [hn₀]
  have hold : ∀ G' u, u < n₀ → n₀ < G' → F.below G' u = s.below (n₀ + 1) u := by
    intro G' u hu hG'
    rw [below_append_eq hFe hS.exprBackward G' u hu, below_fuel_eq hS.exprBackward u G' (n₀ + 1) (by omega) (by omega)]
  have hbmap : F.below (F.exprs.length + 1) (n₀ + 3) =
      [n₀ + 3, n₀ + 2, n₀, n₀ + 1] ++ s.below (n₀ + 1) fm.map := by
    have g0 := hgetF 0 (by omega); have g1 := hgetF 1 (by omega)
    have g2 := hgetF 2 (by omega); have g3 := hgetF 3 (by omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2 g3
    rw [hFl, show n₀ + 4 + 1 = (n₀ + 4) + 1 from rfl, relist_below_getD g3]
    simp only [heS, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show n₀ + 4 = (n₀ + 3) + 1 from rfl, relist_below_getD g2]
    simp only [heM, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show n₀ + 3 = (n₀ + 2) + 1 from rfl, relist_below_getD g0, relist_below_getD g1, heR, heL,
      rotSideNode_refs_wb, rotSideNode_refs_wb, hold (n₀ + 2 + 1) fm.map hml (by omega)]
    simp
  have hBlt : ∀ u, u < n₀ → ∀ x ∈ s.below (n₀ + 1) u, x < n₀ := fun u hu => below_lt hS.exprBackward _ u hu
  have hFold : ∀ u, u < n₀ → F.below (F.exprs.length + 1) u = s.below (n₀ + 1) u := fun u hu =>
    hold _ u hu (by rw [hFl]; omega)
  obtain ⟨s1, s2, s3⟩ := hS.belowSep
  have hforms_cases : ∀ g ∈ F.forms, g ∈ s.forms ∨ g = wf := by
    intro g hg; rw [hFm, List.mem_append, List.mem_singleton] at hg; exact hg
  refine ⟨{ backward := hS.backward
            treesBelow := hS.treesBelow
            fit := hS.fit
            keyed := hS.keyed
            typed := ?_
            exprsBelow := ?_
            exprLinear := ?_
            exprBackward := ?_
            contentsFree := ?_
            contentItems := ?_
            stretchesKeyed := hS.stretchesKeyed
            facesNodup := hS.facesNodup
            keysNodup := hS.keysNodup
            wordsNonempty := hS.wordsNonempty
            formItems := ?_
            mapsFree := ?_
            formsNodup := ?_
            formsInBanks := ?_
            formsGen := ?_
            exprTyped := ?_
            entriesStart := hS.entriesStart
            fixedArity := ?_
            programOn := hS.programOn
            itemsOfTrees := hS.itemsOfTrees
            vertexLeaves := hS.vertexLeaves
            stretchesShaded := hS.stretchesShaded
            contentLetters := ?_
            belowSep := ⟨?_, ?_, ?_⟩
            contentWord := ?_ }, fun g hg => ?_, fun f hf => ?_⟩
  · -- typed
    refine wellTyped_extend hO hext fun i hi hi' => ?_
    rw [hFl] at hi'
    have hty : RG.WellTyped K := hty0
    obtain ⟨src, tgt, he, hs', ht', hon'⟩ := hty i (by rw [hRGe]; simp; omega)
    refine ⟨src, tgt, by rw [hlF i hi', he], ?_, ?_, ?_⟩
    · rw [hvF i hi', hFp]; rw [hprR] at hs'; exact hs'
    · rw [hvF i hi', hFp]; rw [hprR] at ht'; exact ht'
    · rw [hFp]; rw [hprR] at hon'; exact hon'
  · -- exprsBelow
    intro e he
    rw [hFe] at he
    rcases List.mem_append.mp he with he | he
    · exact hS.exprsBelow e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [heR]; cases fm.right <;> exact hp
      · rw [heL]; cases fm.left <;> exact hp
      · trivial
      · trivial
  · -- exprLinear
    intro x
    rw [hargF, hmapF, List.count_append]
    refine ⟨?_, (hS.exprLinear x).2⟩
    have h1 := (hS.exprLinear x).1
    by_cases hx : x = fm.map
    · subst hx
      have : (s.exprs.flatMap ENode.argRefs).count fm.map = 0 := List.count_eq_zero.mpr hG.free
      rw [this]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · by_cases hxn : n₀ ≤ x
      · have : (s.exprs.flatMap ENode.argRefs).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := lt_of_mem_argRefs' hS.exprBackward h; omega
        rw [this]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
      · simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
  · -- exprBackward
    refine exprsBackward_extend hext hS.exprBackward fun i hi hi' c' hc' => ?_
    have hi4 := hi
    rw [hFl] at hi4
    obtain ⟨t, rfl⟩ : ∃ t, i = n₀ + t := ⟨i - n₀, by omega⟩
    have hg := hgetF t (by omega)
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show t < [eR, eL, eM, eS].length by simp; omega)] at hg
    have hg' := Option.some.inj hg
    rw [hg'] at hc'
    have ht4 : t < 4 := by omega
    interval_cases t
    · simp only [List.getElem_cons_zero, heR, rotSideNode_refs_wb, List.not_mem_nil] at hc'
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, heL, rotSideNode_refs_wb, List.not_mem_nil] at hc'
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, heM, ENode.refs, List.mem_cons, List.not_mem_nil,
        or_false] at hc'
      rcases hc' with rfl | rfl | rfl <;> omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, heS, ENode.refs, List.mem_singleton] at hc'
      subst hc'; omega
  · -- contentsFree
    refine ⟨by rw [hFf]; exact hS.contentsFree.1, fun f hf => ?_⟩
    rw [hFf] at hf
    rw [hrefF]
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hcfree f hf h
    · have := hcont f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · omega
      · omega
      · exact (hG.faces f hf).1 h.symm
      · omega
  · -- contentItems
    intro f hf
    rw [hFf] at hf
    obtain ⟨its, hl, hF'⟩ := hS.contentItems f hf
    exact ⟨its, by rw [hlold _ (hcont f hf), hl], hF'⟩
  · -- formItems
    intro g hg
    rcases hforms_cases g hg with hg | rfl
    · obtain ⟨src, tgt, h1, h2⟩ := hS.formItems g hg
      obtain ⟨n1, n2⟩ := form_lt' hS hg
      exact ⟨src, tgt, by rw [hlold _ n1, h1], by rw [hlold _ n2, h2]⟩
    · refine ⟨S', T₂ ++ T₁, ?_, ?_⟩
      · rw [hwfn, hlold _ hnlt, exprLegs_eq K s n hnlt, hgn]
        simp only [ENode.legs, if_pos hnode_lt, hG.nodeLegs, Option.bind_some, if_true]
        rw [← hG.letters, splitItems_of_append _ _ _ hG.ne]
        rfl
      · rw [hwfm, hlF _ (by omega)]; exact hl3
  · -- mapsFree
    intro g hg
    rcases hforms_cases g hg with hg | rfl
    · obtain ⟨h1, h2, h3⟩ := hS.mapsFree g hg
      obtain ⟨n1, n2⟩ := form_lt' hS hg
      obtain ⟨a1, -, -⟩ := hG.forms g hg
      refine ⟨?_, fun h => ?_, fun f hf => h3 f (hFf ▸ hf)⟩
      · rw [hargF]
        intro h
        rcases List.mem_append.mp h with h | h
        · exact h1 h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h
          · omega
          · omega
          · exact a1 h
          · omega
      · rw [hmapF] at h
        obtain ⟨b, hb⟩ := h2 h
        exact ⟨b, by rw [hFe, List.getElem?_append_left n1, hb]⟩
    · rw [hwfm]
      refine ⟨?_, fun h => ?_, fun f hf => ?_⟩
      · rw [hargF]
        intro h
        rcases List.mem_append.mp h with h | h
        · have := lt_of_mem_argRefs' hS.exprBackward h; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h <;> omega
      · rw [hmapF] at h
        have := lt_of_mem_refs hS.exprBackward
          ((flatMap_sublist_of (fun e => by cases e <;> simp [ENode.mapRefs, ENode.refs]) s.exprs).subset h)
        omega
      · rw [hFf] at hf; have := hcont f hf; omega
  · -- formsNodup
    obtain ⟨h1, h2⟩ := hS.formsNodup
    rw [hFm, List.map_append, List.map_append]
    refine ⟨List.nodup_append.mpr ⟨h1, by simp, fun a ha b hb => ?_⟩,
      List.nodup_append.mpr ⟨h2, by simp, fun a ha b hb => ?_⟩⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      exact (hG.forms g hg).2.1
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      have := (form_lt' hS hg).2
      rw [hwfm]; omega
  · -- formsInBanks
    intro g hg
    rcases hforms_cases g hg with hg | rfl
    · exact hS.formsInBanks g hg
    · refine ⟨fun N hN => ?_, fun N hN => ?_⟩
      · simp only [hwf, wrapForm, rotateForm, Option.map_eq_some_iff] at hN
        obtain ⟨b, hb, rfl⟩ := hN
        exact ops.rotWire_bank true _ b (hR b hb) hpon
      · simp only [hwf, wrapForm, rotateForm, Option.map_eq_some_iff] at hN
        obtain ⟨b, hb, rfl⟩ := hN
        exact ops.rotWire_bank false _ b (hL b hb) hpon
  · -- formsGen
    intro g hg
    rcases hforms_cases g hg with hg | rfl
    · rw [hvold _ (form_lt' hS hg).2]; exact hS.formsGen g hg
    · rw [hwfm, hvF _ (by omega)]; exact hgenR hbank hG.gen
  · -- exprTyped
    refine exprTyped_extend_of hO hext hS.exprTyped hS.exprBackward fun i hi hi' => ?_
    have hi4 := hi
    rw [hFl] at hi4
    obtain ⟨t, rfl⟩ : ∃ t, i = n₀ + t := ⟨i - n₀, by omega⟩
    have hg := hgetF t (by omega)
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show t < [eR, eL, eM, eS].length by simp; omega)] at hg
    have hg' := Option.some.inj hg
    have ht4 : t < 4 := by omega
    have hETR : RG.ExprTyped K := hET hS.exprTyped hS.exprBackward
    have hTR := hETR (n₀ + t) (by rw [hRGe]; simp; omega)
    have hRt : RG.exprs[n₀ + t]'(by rw [hRGe]; simp; omega) = [eR, eL, eM, eS][t]'(by simp; omega) := by
      simp only [hRGe]; rw [List.getElem_append_right (by omega)]
      simp only [hn₀, Nat.add_sub_cancel_left, List.cons_append, List.nil_append]
      interval_cases t <;> rfl
    simp only [hg']
    rw [hRt] at hTR
    interval_cases t
    · simp only [List.getElem_cons_zero, heR]; cases fm.right <;> trivial
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, heL]; cases fm.left <;> trivial
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, heM] at hTR ⊢
      rw [hvF n₀ (by omega), hvF (n₀ + 1) (by omega), hvF fm.map (by omega)]
      exact hTR
    · trivial
  · -- fixedArity
    intro e he
    rw [hFe] at he
    rcases List.mem_append.mp he with he | he
    · exact hS.fixedArity e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [heR]; cases fm.right <;> trivial
      · rw [heL]; cases fm.left <;> trivial
      · trivial
      · trivial
  · -- contentLetters
    intro f hf
    rw [hFf] at hf
    rw [hvold _ (hcont f hf)]
    exact hS.contentLetters f hf
  · -- belowSep: contents
    rw [hFf, relist_flatMap_congr fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact hFold _ (hcont f hf)]
    exact s1
  · -- belowSep: maps
    rw [hFm, List.map_append, List.flatMap_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hwfm, hbmap, relist_flatMap_congr fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hFold _ (form_lt' hS hg).2]
    refine List.nodup_append.mpr ⟨s2, ?_, fun a ha b hb => ?_⟩
    · refine List.nodup_append.mpr ⟨by simp, hG.belowNodup, fun a ha b hb => ?_⟩
      have := hBlt _ hml b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    · obtain ⟨u, hu, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
      have hgl := (form_lt' hS hg).2
      rcases List.mem_append.mp hb with hb | hb
      · have := hBlt _ hgl a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        omega
      · intro e; subst e
        exact (hG.forms g hg).2.2 a ha hb
  · -- belowSep: contents against maps
    intro f hf g hg hne x hx hx'
    rw [hFf] at hf
    rw [hFold _ (hcont f hf)] at hx
    rcases hforms_cases g hg with hg | rfl
    · rw [hFold _ (form_lt' hS hg).2] at hx'
      exact s3 f hf g hg hne x hx hx'
    · rw [hwfm, hbmap] at hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · have := hBlt _ (hcont f hf) x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        omega
      · exact (hG.faces f hf).2 (Ne.symm hne) x hx hx'
  · -- contentWord
    intro f hf
    rw [hFf] at hf
    rw [hvold _ (hcont f hf)]
    exact hS.contentWord f hf
  · -- forms sound
    rcases hforms_cases g hg with hg | rfl
    · exact (hF.1 g hg).extend' hO hext
    · exact hsoundF
  · -- every face has a form
    rw [hFf] at hf
    by_cases hfn : f.2.2 = n
    · exact ⟨wf, by rw [hFm]; simp, hfn.symm⟩
    · obtain ⟨g, hg, hgn⟩ := hF.2 f hf hfn
      exact ⟨g, by rw [hFm]; exact List.mem_append_left _ hg, hgn⟩

end Fix

end SymPlGH.Paper.Section14Record
