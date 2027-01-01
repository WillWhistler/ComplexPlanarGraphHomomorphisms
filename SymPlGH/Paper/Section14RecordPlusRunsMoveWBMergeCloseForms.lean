module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageFaces

/-!
# The runs of the stored forms after a closing of the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The closing of the content of a face against the string of a node (`Record.mgClose`) writes two closing nodes, one for
the map of the stored form of the content and one for its node, both closed at the same cut of their common target by
the same identities and pairing (`Record.mgClose_eq`). So the runs of the stored forms are kept
(`Record.formsRun_mgClose`): the forms of the other contents keep their old runs, renamed into the grown program
(`formRunsE_ren`); the new form of the closed content has the map and the node of the old form, each followed by the
same identities and pairing, whose runs follow by `formRunsE_comp`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The closing as a record**: the program grows by the dual of the node when the passage is inverse, the two
closing nodes are appended, the content of the face is the second, and the stored form of the content becomes the
form of the two closings. -/
theorem Record.mgClose_eq (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (pos p : ℕ) (inv : Bool) :
    s.mgClose fi pos p inv = { s with
      program := s.program ++ (if inv then [.dual p] else [])
      exprs := s.exprs ++ [.close fm.map pos (if inv then s.program.length else p),
        .close fm.node pos (if inv then s.program.length else p)]
      faces := s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 1))
      forms := s.forms.map fun h => if h.node = fm.node then ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
        else h } := by
  cases inv
  · have hfo' : s.formOfNode (s.contentOf fi) = some fm := hfo
    simp only [Record.mgClose, Bool.false_eq_true, ↓reduceIte, hfo', Record.pushExprs, Record.pushExpr,
      Record.setContent, Record.setForm, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  · have hfo' : ({ s with program := s.program ++ [.dual p] } : Record).formOfNode
        (({ s with program := s.program ++ [.dual p] } : Record).contentOf fi) = some fm := hfo
    simp only [Record.mgClose, ↓reduceIte, hfo', Record.pushExprs, Record.pushExpr,
      Record.setContent, Record.setForm, List.append_assoc, List.cons_append, List.nil_append]

/-- **The runs of the stored forms after a closing** (see the head of the file): at a record whose expressions are
typed and covered, whose stored forms and contents have items, whose contents are distinct, and whose closing is
typed, the closing keeps the runs of the stored forms when it keeps the shared leaves and the closed content has no
occurrence of a shared leaf. -/
theorem Record.formsRun_mgClose {s : Record} (hl : Cat.WordsListed s.program) (hold : Cat.OldWords s.program)
    (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hNew : Cat.FlatNew)
    (hB : Backward s.program) (hT : s.WellTyped K) (hbelow : ∀ e ∈ s.exprs, e.NodesBelow s.program.length)
    (hEB : s.ExprsBackward) (hcov : s.Covered Cat K)
    (hfI : ∀ g ∈ s.forms, ∃ src tgt, s.exprLegs K g.node = some ([], tgt) ∧ s.exprLegs K g.map = some (src, tgt))
    (hcl : ∀ f ∈ s.faces, ∃ tgt, s.exprLegs K f.2.2 = some ([], tgt))
    {fi pos p : ℕ} {inv : Bool} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hp : p < s.program.length)
    (hcu : ∀ f < s.faces.length, f ≠ fi → Record.faceContent s f ≠ Record.faceContent s fi)
    (hT' : (s.mgClose fi pos p inv).WellTyped K)
    (hsh : ∀ q, Record.SharedLeaf K (s.mgClose fi pos p inv) q ↔ Record.SharedLeaf K s q)
    (hshNo : ∀ q, Record.SharedLeaf K (s.mgClose fi pos p inv) q → ∀ p' x,
      ¬ OccLetter (Cat.plusProgram (s.mgClose fi pos p inv).program)
        (Record.nodeTagged Cat K (s.mgClose fi pos p inv) (s.exprs.length + 1))
        (Cat.flatAddr (s.mgClose fi pos p inv).program q) p' x)
    (hfr : Record.FormsRun Cat K s) :
    Record.FormsRun Cat K (s.mgClose fi pos p inv) := by
  have hshape := Record.mgClose_eq s hfo pos p inv
  set s' := s.mgClose fi pos p inv with hs'
  set more : WordProgram := if inv then [.dual p] else [] with hmore
  set p₀ := if inv then s.program.length else p with hp₀
  set n := s.exprs.length with hn
  have hprog : s'.program = s.program ++ more := by rw [hshape]
  have hex : s'.exprs = s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by rw [hshape]
  have hfaces : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, n + 1)) := by rw [hshape]
  have hforms : s'.forms = s.forms.map fun h => if h.node = fm.node then ⟨n + 1, fm.right, fm.left, n⟩ else h := by
    rw [hshape]
  have hX : s.Extends s' := ⟨⟨more, hprog⟩, ⟨_, hex⟩⟩
  have hE := progExt_of_extends Cat hCat hB hX
  have hon := itemsOn_of_wellTyped hT
  have hR : ProgRename (Cat.plusProgram s.program) (Cat.plusProgram s'.program) (extRen Cat s s') :=
    PlusCatalogue.plusProgram_progRename _ hE.flat
  have hA : ∀ q < s.program.length, Cat.flatAddr s'.program q = extRen Cat s s' (Cat.flatAddr s.program q) :=
    fun q hq => (PlusCatalogue.plusRen_flatAddr _ hE.flat q hq).symm
  have hNewA : ∀ q, s.program.length ≤ q → q < s'.program.length → ∀ a,
      extRen Cat s s' a ≠ Cat.flatAddr s'.program q := by
    intro q h₁ h₂ a
    have hlow : (Cat.flat s.program).length ≤ Cat.flatAddr s'.program q := by
      rw [hprog]; exact hNew s.program more hB q h₁ (by rw [← List.length_append, ← hprog]; exact h₂)
    exact plusRen_ne_new Cat hE.flat hlow (Cat.flatAddr_lt s'.program q h₂)
  have hleaf : ∀ q, IsProgLeaf s'.program q → IsProgLeaf s.program q := by
    rintro q ⟨hq, c, o, h⟩
    by_cases hq0 : q < s.program.length
    · refine ⟨hq0, c, o, ?_⟩
      rw [hprog, List.getD_eq_getElem?_getD, List.getElem?_append_left hq0] at h
      rwa [List.getD_eq_getElem?_getD]
    · exfalso
      rw [hprog, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)] at h
      rw [hprog, List.length_append] at hq
      rw [hmore] at h hq
      cases inv
      · simp at hq; omega
      · have : q - s.program.length = 0 := by simp at hq; omega
        rw [this] at h; simp at h
  have hTo : ∀ c < n, Record.nodeTagged Cat K s' c = renameP (extRen Cat s s') (Record.nodeTagged Cat K s c) :=
    fun c hc => nodeTagged_extendOf hCat hK hB hT hbelow hEB hcov hX hc
  obtain ⟨hml, hrs, hma⟩ := markers_noLegs (Cat := Cat) (K := K) hK hB hbelow hprog hex (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial)
  -- the old form of the closed content
  have hfmm : fm ∈ s.forms := List.mem_of_find?_eq_some hfo
  have hfmn : fm.node = s.contentOf fi := by simpa using List.find?_some hfo
  obtain ⟨src, tgt, hln, hlm⟩ := hfI fm hfmm
  have hmap_lt : fm.map < n := Record.exprLegs_lt hlm
  have hnode_lt : fm.node < n := Record.exprLegs_lt hln
  obtain ⟨Xm, hXm⟩ := Record.plusFrom_some hl hold hT hcov hlm
  obtain ⟨Xn, hXn⟩ := Record.plusFrom_some hl hold hT hcov hln
  have hTm : Record.nodeTagged Cat K s fm.map = Xm := by unfold Record.nodeTagged; rw [hXm]; rfl
  have hTn : Record.nodeTagged Cat K s fm.node = Xn := by unfold Record.nodeTagged; rw [hXn]; rfl
  -- the cut of the common target
  have hlen' : s'.exprs.length = n + 2 := by rw [hex]; simp [hn]
  have hgetN : s'.exprs[n + 1]'(by omega) = .close fm.node pos p₀ := by simp [hex, hn]
  have hgetM : s'.exprs[n]'(by omega) = .close fm.map pos p₀ := by simp [hex, hn]
  have hlegM : s'.exprLegs K fm.map = some (src, tgt) := by
    rw [exprLegs_extend hK hX hB hbelow hon _ hmap_lt, hlm]
  have hlegN : s'.exprLegs K fm.node = some ([], tgt) := by
    rw [exprLegs_extend hK hX hB hbelow hon _ hnode_lt, hln]
  obtain ⟨c, d, hc, hd⟩ : ∃ c d, splitItems s'.program pos tgt = some c ∧
      splitItems s'.program (2 * (s'.program.word p₀).length) c.2 = some d := by
    obtain ⟨src', tgt', hlg, -⟩ := hT' (n + 1) (by omega)
    rw [exprLegs_eq K s' (n + 1) (by omega), hgetN] at hlg
    simp only [ENode.legs, show fm.node < n + 1 by omega, ite_true, hlegN, Option.bind_some] at hlg
    obtain ⟨c, hc, hlg⟩ := Option.bind_eq_some_iff.mp hlg
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hlg
    exact ⟨c, d, hc, hd⟩
  set Q := Cat.capStepM s'.program (Cat.ports s'.program c.1) (Cat.flatAddr s'.program p₀, true)
    (Cat.ports s'.program d.2) with hQ
  have hplus : ∀ a < n, ∀ x, (Cat.plusFrom s.program (Cat.legTag s.program) K (s.exprLegs K) 0 [] s.exprs).getD a
      none = some x → (Cat.plusFrom s'.program (Cat.legTag s'.program) K (s'.exprLegs K) 0 [] s'.exprs).getD a none =
        some (renameP (extRen Cat s s') x) := by
    intro a ha x hx
    rw [plusFrom_extendOf hCat hK hB hT hbelow hEB hcov hX ha, hx]; rfl
  have hm' : Record.nodeTagged Cat K s' n = .comp (renameP (extRen Cat s s') Xm) Q := by
    unfold Record.nodeTagged
    rw [PlusCatalogue.plusFrom_close (Cat := Cat) (ws := s'.program) (Cat.legTag s'.program) K (s'.exprLegs K)
      s'.exprs (by omega) hgetM hmap_lt, hplus _ hmap_lt _ hXm, hlegM]
    simp only [Option.bind_some, hc, hd, Option.map_some, Option.getD_some]
    rfl
  have hn' : Record.nodeTagged Cat K s' (n + 1) = .comp (renameP (extRen Cat s s') Xn) Q := by
    unfold Record.nodeTagged
    rw [PlusCatalogue.plusFrom_close (Cat := Cat) (ws := s'.program) (Cat.legTag s'.program) K (s'.exprLegs K)
      s'.exprs (by omega) hgetN (by omega), hplus _ hnode_lt _ hXn, hlegN]
    simp only [Option.bind_some, hc, hd, Option.map_some, Option.getD_some]
    rfl
  have hQt : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t := by
    intro e he l s t h
    rcases PlusCatalogue.leaves_capStepM (Cat := Cat) (ws := s'.program) _ _ _ 0 e he with ⟨w, hw⟩ | rfl
    · rw [hw] at h; cases h
    · cases h
  -- the faces and contents after the closing
  have hflen : s'.faces.length = s.faces.length := by rw [hfaces, List.length_modify]
  have hcont : ∀ f < s.faces.length, Record.faceContent s' f =
      if f = fi then n + 1 else Record.faceContent s f := by
    intro f hf
    unfold Record.faceContent
    rw [hfaces, Record.getD_modify_face]
    by_cases h : f = fi
    · subst h; simp [hf]
    · simp [Ne.symm h, h]
  have hclt : ∀ f < s.faces.length, Record.faceContent s f < n := by
    intro f hf
    obtain ⟨t, ht⟩ := hcl _ (List.getElem_mem hf)
    have e : Record.faceContent s f = (s.faces[f]'hf).2.2 := by
      unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hf]
    rw [e]; exact Record.exprLegs_lt ht
  have hfiC : Record.faceContent s fi = fm.node := by rw [hfmn]; rfl
  -- the items, hence the shared leaves, are those before the closing
  set rOld : Record := { s' with faces := s.faces, forms := s.forms } with hrOld
  have hitems : s'.allItems = rOld.allItems := by
    show s'.faces.flatMap _ = s.faces.flatMap _
    rw [hfaces]
    exact flatMap_modify_of (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten)
      (fun f => (f.1, f.2.1, n + 1)) (fun _ => rfl) _ _
  have hshO : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K rOld q := by
    intro q
    unfold Record.SharedLeaf Record.itemNodes
    rw [hitems]
    exact Iff.rfl
  have hTO : Record.nodeTagged Cat K rOld = Record.nodeTagged Cat K s' := nodeTagged_congr rfl rfl
  intro g' hg' f hf hcf
  rw [hforms] at hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  rw [hflen] at hf
  by_cases htop : g.node = fm.node
  · -- the closed content
    rw [if_pos htop] at hcf ⊢
    have hff : f = fi := by
      by_contra hne
      rw [hcont f hf, if_neg hne] at hcf
      have := hclt f hf; simp only at hcf; omega
    subst hff
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hf⟩ := hfr fm hfmm f hf hfiC
    have HM := formRunsE_ren (r := s) (r' := rOld) (fm := fm) (fm' := fm) hR hA hNewA hleaf
      (by rw [hTO, hTo _ hmap_lt]) (by rw [hTO, hTo _ hnode_lt]) hml hrs hma
      (fun q _ => (hshO q).symm.trans (hsh q))
      (fun f' hf' hne => ⟨f', hf', hne, fun e' he' => by
        have hlt : Record.faceContent s f' < n := hclt f' hf'
        change e' ∈ markers (Record.nodeTagged Cat K rOld (Record.faceContent s f')) at he'
        rw [hTO, hTo _ hlt, markers_progRename hR] at he'
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
        exact ⟨e₀, he₀, rfl⟩⟩) Hf
    refine formRunsE_comp (r := rOld) (r' := s') (fm := fm) (fm' := ⟨n + 1, fm.right, fm.left, n⟩) Q HM rfl
      ?_ ?_ (fun o x y φ => PlusCatalogue.runJoins_capStepM _ _ _ _ o x y φ) hQt
      (fun o => compPairs_capStepM _ _ _ _ _ o) rfl rfl rfl hshO ?_ ?_
    · show Record.nodeTagged Cat K s' n = _
      rw [hm', hTO, hTo _ hmap_lt, hTm]
    · show Record.nodeTagged Cat K s' (n + 1) = _
      rw [hn', hTO, hTo _ hnode_lt, hTn]
    · intro q hq p' x hx
      have hq' := (hshO q).mpr hq
      obtain ⟨hp', B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
      set E := renameP (extRen Cat s s') Xn with hE'
      refine hshNo q hq' p' _ ((occLetter_iff _ _ _ _ _).mpr ⟨hp', { B with leaf := B.leaf + leafCount E }, ?_, rfl⟩)
      rw [hn']
      refine (occAt_comp0 _ _ _ _ _).mpr (Or.inr ⟨by simp, ?_⟩)
      simpa using hB'
    · intro f' hf' hne
      rw [hflen] at hf'
      have hf'0 : f' ≠ f := by
        rintro rfl; exact hne (by rw [hcont f' hf', if_pos rfl])
      refine ⟨f', hf', ?_, ?_⟩
      · show Record.faceContent s f' ≠ fm.node
        rw [← hfiC]; exact hcu f' hf' hf'0
      · show markers (Record.nodeTagged Cat K s' (Record.faceContent s' f')) =
          markers (Record.nodeTagged Cat K rOld (Record.faceContent s f'))
        rw [hcont f' hf', if_neg hf'0, hTO]
  · -- the other contents
    rw [if_neg htop] at hcf ⊢
    obtain ⟨src₁, tgt₁, hln₁, hlm₁⟩ := hfI g hg
    have hgn : g.node < n := Record.exprLegs_lt hln₁
    have hgm : g.map < n := Record.exprLegs_lt hlm₁
    have hff : f ≠ fi := by
      rintro rfl; rw [hcont _ hf, if_pos rfl] at hcf; omega
    rw [hcont f hf, if_neg hff] at hcf
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hf⟩ := hfr g hg f hf hcf
    refine ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_ren hR hA hNewA hleaf (hTo _ hgm) (hTo _ hgn)
      hml hrs hma (fun q _ => hsh q) (fun f' hf' hne => ?_) Hf⟩
    rw [hflen] at hf'
    by_cases h0 : f' = fi
    · subst h0
      refine ⟨f', hf', by rw [hfiC]; exact fun h => htop h.symm, fun e' he' => ?_⟩
      rw [hcont f' hf', if_pos rfl, hn', markers_comp0 _ _ hQt, markers_progRename hR, ← hTn, ← hfiC] at he'
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
      exact ⟨e₀, he₀, rfl⟩
    · rw [hcont f' hf', if_neg h0] at hne
      refine ⟨f', hf', hne, fun e' he' => ?_⟩
      rw [hcont f' hf', if_neg h0, hTo _ (hclt f' hf'), markers_progRename hR] at he'
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
      exact ⟨e₀, he₀, rfl⟩


/-- Beyond the old program the closing writes no letter. -/
theorem mgClose_getD_ne_letter {s : Record} {fi pos p : ℕ} {inv : Bool} {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) {q : ℕ} (hq : s.program.length ≤ q) (c : ℕ) (o : Bool) :
    (s.mgClose fi pos p inv).program.getD q .empty ≠ .letter c o := by
  intro h
  rw [Record.mgClose_eq s hfo pos p inv] at h
  simp only at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hq] at h
  cases inv
  · simp at h
  · by_cases he : q - s.program.length = 0
    · rw [he] at h; simp at h
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- **The closing keeps the shared leaves** when the node closed against lies below a root: its items and trees are
those before it, and the port of the two closings, the node or its dual, reaches only what the node reaches. -/
theorem sharedLeaf_mgClose {s : Record} (hB : Backward s.program) (hE : ∀ e ∈ s.exprs, e.NodesBelow s.program.length)
    (hT : ∀ t ∈ s.trees, t.NodesBelow s.program.length) (hIn : ∀ it ∈ s.allItems, it.node < s.program.length)
    {fi pos p : ℕ} {inv : Bool} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (hp : p < s.program.length) (hpr : ∃ x ∈ Record.roots s, ProgReach s.program x p) (q : ℕ) :
    Record.SharedLeaf K (s.mgClose fi pos p inv) q ↔ Record.SharedLeaf K s q := by
  have hshape := Record.mgClose_eq s hfo pos p inv
  set t := s.mgClose fi pos p inv with ht
  set p₀ := if inv then s.program.length else p with hp₀
  have htp : t.program = s.program ++ (if inv then [.dual p] else []) := by rw [hshape]
  have hte : t.exprs = s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by rw [hshape]
  have hitems : t.allItems = s.allItems := by
    show t.faces.flatMap _ = s.faces.flatMap _
    rw [hshape]
    exact flatMap_modify_of (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten)
      (fun f => (f.1, f.2.1, s.exprs.length + 1)) (fun _ => rfl) _ _
  have hnodes : Record.itemNodes t = Record.itemNodes s := by
    unfold Record.itemNodes; rw [hitems, hshape]; rfl
  have hrootlt : ∀ p' ∈ Record.roots s, p' < s.program.length := by
    intro p' hp'
    unfold Record.roots at hp'
    rcases List.mem_append.mp hp' with hp' | hp'
    · rcases mem_itemNodes.mp hp' with hp' | ⟨κ, hp'⟩ | ⟨κ, d, hp'⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp'; exact hIn it hit
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp'; exact RTree.crossKN_below u (hT u hu) _ hx
      · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp'; exact RTree.readKND_below u (hT u hu) _ hx
    · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp'
      exact portRoots_lt (hE e he) p' hpe
  have hp₀down : ∀ {x}, x < s.program.length → ProgReach t.program p₀ x → ProgReach s.program p x := by
    intro x hx hr
    rw [hp₀] at hr; split at hr
    · rename_i hi
      have hg : t.program.getD s.program.length .empty = .dual p := by
        rw [htp]; simp only [hi, ↓reduceIte]; exact getD_snoc_self
      rw [progReach_dual_iff hg] at hr
      rcases hr with h | hr
      · omega
      · rw [htp] at hr; exact progReach_of_append hB hp hr
    · rw [htp] at hr; exact progReach_of_append hB hp hr
  by_cases hq : q < s.program.length
  · refine sharedLeaf_congr_roots (by rw [htp]; exact List.getD_append _ _ _ _ hq) fun _ => ?_
    constructor
    · rintro ⟨x, hx, hr⟩
      unfold Record.roots at hx
      rw [hnodes, hte, List.flatMap_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have hxr : x ∈ Record.roots s := by unfold Record.roots; exact List.mem_append_left _ hx
        exact ⟨x, hxr, by rw [htp] at hr; exact progReach_of_append hB (hrootlt x hxr) hr⟩
      · rcases List.mem_append.mp hx with hx | hx
        · have hxr : x ∈ Record.roots s := by unfold Record.roots; exact List.mem_append_right _ hx
          exact ⟨x, hxr, by rw [htp] at hr; exact progReach_of_append hB (hrootlt x hxr) hr⟩
        · have hx' : x = p₀ := by simpa [ENode.portRoots] using hx
          subst hx'
          obtain ⟨y, hy, hyp⟩ := hpr
          exact ⟨y, hy, progReach_trans hyp (hp₀down hq hr)⟩
    · rintro ⟨x, hx, hr⟩
      refine ⟨x, ?_, by rw [htp]; exact (progReach_append hB _ (hrootlt x hx)).mpr hr⟩
      unfold Record.roots at hx ⊢
      rw [hnodes, hte, List.flatMap_append]
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_append_left _ hx)
  · have hn : ∀ r : Record, (∀ c o, r.program.getD q .empty ≠ .letter c o) → ¬ Record.SharedLeaf K r q := by
      rintro r h ⟨⟨c, o, hc, -⟩, -⟩; exact h c o hc
    have hs : ∀ c o, s.program.getD q .empty ≠ .letter c o := by
      intro c o h; rw [List.getD_eq_default _ _ (by omega)] at h; cases h
    have ht' : ∀ c o, t.program.getD q .empty ≠ .letter c o := fun c o =>
      mgClose_getD_ne_letter (pos := pos) (p := p) (inv := inv) hfo (Nat.le_of_not_gt hq) c o
    exact ⟨fun h => absurd h (hn _ ht'), fun h => absurd h (hn _ hs)⟩


/-- **The runs of the stored forms after the dead root is closed** (`Record.rootCloseOp`): the closing keeps them
(`Record.formsRun_mgClose`), and removing the items of the key of the root and emptying the tree of its vertex keeps
the program, the expressions, the contents, the forms and the shared leaves. -/
theorem Record.formsRun_rootCloseOp {s : Record} (hl : Cat.WordsListed s.program) (hold : Cat.OldWords s.program)
    (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hNew : Cat.FlatNew)
    (hB : Backward s.program) (hT : s.WellTyped K) (hbelow : ∀ e ∈ s.exprs, e.NodesBelow s.program.length)
    (hEB : s.ExprsBackward) (hcov : s.Covered Cat K)
    (hTb : ∀ t ∈ s.trees, t.NodesBelow s.program.length) (hIn : ∀ it ∈ s.allItems, it.node < s.program.length)
    (hIT : ∀ it ∈ s.allItems, it ∈ s.rtrees.flatMap RTree.ritems)
    (hfI : ∀ g ∈ s.forms, ∃ src tgt, s.exprLegs K g.node = some ([], tgt) ∧ s.exprLegs K g.map = some (src, tgt))
    (hcl : ∀ f ∈ s.faces, ∃ tgt, s.exprLegs K f.2.2 = some ([], tgt))
    {fi pos v : ℕ} {ρ : ℕ × ℕ × Bool} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (hv : ∀ w ∈ s.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ.1) (hk : (s.trees.flatMap RTree.keys).Nodup)
    (hc : (ρ.1, ρ.2.1) ∈ Record.crossingItems s)
    (hcu : ∀ f < s.faces.length, f ≠ fi → Record.faceContent s f ≠ Record.faceContent s fi)
    (hT' : (s.rootCloseOp fi pos v ρ).WellTyped K)
    (hshNo : ∀ q, Record.SharedLeaf K (s.rootCloseOp fi pos v ρ) q → ∀ p' x,
      ¬ OccLetter (Cat.plusProgram (s.rootCloseOp fi pos v ρ).program)
        (Record.nodeTagged Cat K (s.rootCloseOp fi pos v ρ) (s.exprs.length + 1))
        (Cat.flatAddr (s.rootCloseOp fi pos v ρ).program q) p' x)
    (hfr : Record.FormsRun Cat K s) :
    Record.FormsRun Cat K (s.rootCloseOp fi pos v ρ) := by
  set t := s.mgClose fi pos ρ.2.1 (!ρ.2.2) with ht
  have hpl : ρ.2.1 < s.program.length := by
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hc
    exact RTree.crossKN_below u (hTb u hu) _ hx
  have hpr : ∃ x ∈ Record.roots s, ProgReach s.program x ρ.2.1 :=
    ⟨ρ.2.1, by unfold Record.roots; exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨_, hc⟩))),
      .refl _⟩
  have hshT := sharedLeaf_mgClose (K := K) (pos := pos) (inv := !ρ.2.2) hB hbelow hTb hIn hfo hpl hpr
  have hshR : ∀ q, Record.SharedLeaf K (s.rootCloseOp fi pos v ρ) q ↔ Record.SharedLeaf K t q := by
    intro q
    by_cases hq : q < s.program.length
    · exact (sharedLeaf_rootCloseOp K s fi pos v ρ hB hbelow hTb hIn hIT hv hk hc hfo hq).trans (hshT q).symm
    · have hn : ∀ c o, t.program.getD q .empty ≠ .letter c o := fun c o =>
        mgClose_getD_ne_letter (pos := pos) (p := ρ.2.1) (inv := !ρ.2.2) hfo (Nat.le_of_not_gt hq) c o
      constructor
      · rintro ⟨⟨c, o, hco, -⟩, -⟩; exact absurd hco (hn c o)
      · rintro ⟨⟨c, o, hco, -⟩, -⟩; exact absurd hco (hn c o)
  have hfrT : Record.FormsRun Cat K t :=
    Record.formsRun_mgClose hl hold hCat hK hNew hB hT hbelow hEB hcov hfI hcl hfi hfo hpl hcu hT' hshT
      (fun q hq p' x => hshNo q ((hshR q).mpr hq) p' x) hfr
  refine formsRun_of_eq (r := t) (r' := s.rootCloseOp fi pos v ρ) rfl rfl ?_ (fun f => ?_) rfl (fun q => hshR q) hfrT
  · show ((t.faces.map _)).length = _; rw [List.length_map]
  · unfold Record.faceContent
    show ((t.faces.map fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)).getD f
      ([], [], 0)).2.2 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases t.faces[f]? <;> rfl

end SymPlGH.Paper.Section14Record
