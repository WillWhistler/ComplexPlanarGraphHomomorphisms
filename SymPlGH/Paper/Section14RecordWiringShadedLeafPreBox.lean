module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsCups
public import SymPlGH.Paper.Section14RecordWiringShadedLeafSeries

/-!
# The row of the shaded doubled leaf up to the record before the box sends the old occurrences back
(Lemma 14.39 (b), (d))

From the record after the head of the row (`Record.slRrE`) to the record before the box (`Record.slPreBox`), the
operations are the rotations of the pipeline (`Record.RotContent`), the placed cups with their crossings inside the
face (`Record.cupWrapIn`, a transfer of the runs whose old nodes include those of the program before the move), the
cups of the trees of the left side, a record with the same diagram and the flip of the items (`Record.FlipItems`);
each sends the occurrences of the nodes of the program before the move back (`Record.slRot_wrap_occs`,
`Record.slIStage_occs`, `Record.SlLeftState.run_occs`, `Record.slPreBox_finish_occs`, `slPreBox_row_holds_occs`),
and so does the row (`slPreBoxOccs_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section RotWrap

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r : Record} {d : ℕ}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The two rotations of the content of `W` from the start of the row**, keeping the runs of the diagram, to a record
with the facts of the row whose face `W` reads `S_u B S_h ρ A` through the re-rooting and holds the rotated content. -/
theorem Record.slRot_wrap_occs (hI : RunInv K r) (h : SLShape r d) (hWE : SLWEnds r d) (hK : K.DetachedLocal)
    {Rc : Record} (hWL : Cat.WordsListed Rc.program) (hOW : Cat.OldWords Rc.program)
    (F₀ : Record.WrapFacts Cat K (r.slRrE Rc d)) (hEr : r.Extends Rc)
    (hR : (r.slRf₂ ops d).1.Extends Rc) {lo hi : ℕ}
    (hno : Record.NoOcc Cat K (r.slRrE Rc d) lo hi) (hhi : hi ≤ Rc.program.length)
    {N : ℕ} (hN : N ≤ (r.slRrE Rc d).program.length) :
    ∃ (rs : List Record) (s₂ : Record), List.IsChain (Record.RunLink Cat K) (r.slRrE Rc d :: rs) ∧
      rs.getLastD (r.slRrE Rc d) = s₂ ∧ Record.WrapFacts Cat K s₂ ∧
      s₂ = { r.slRrE Rc d with faces := s₂.faces } ∧ s₂.faces.length = r.faces.length ∧
      Record.faceReading (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
        (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ∧
      Record.faceContent s₂ (Section14Record.faceOf r (r.graph.L d)) = (r.slRf₂ ops d).2.node ∧
      (∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) →
        s₂.faces.getD f ([], [], 0) = (r.slRrE Rc d).faces.getD f ([], [], 0)) ∧
      (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 =
        (r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 ∧
      Record.NoOcc Cat K s₂ lo hi ∧ (∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound) ∧
      Record.OldOccs Cat K N (r.slRrE Rc d) s₂ := by
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  set s₀ := r.slRrE Rc d with hs₀
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hWlt := hWE.W_lt
  obtain ⟨ta, ht⟩ := Record.slRrE_track hI h hK hEr hWlt
  have hrd0 : (Record.faceReading (r.faces.getD iW ([], [], 0))).map rl =
      (r.slY₀ d).map rl ++ ((r.slA d).map rl ++ Ms.map rl) := by
    rw [show r.faces.getD iW ([], [], 0) = r.slW d from rfl, hread]; simp
  rw [hrd0] at ht
  set Q : Record → Prop := fun s => s = { s₀ with faces := s.faces } ∧ Record.NoOcc Cat K s lo hi ∧
    Record.OldOccs Cat K N s₀ s with hQd
  have hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V := by
    rintro s V fi Y C hrc hV ⟨hs, hn, ho⟩
    refine ⟨?_, Record.NoOcc.rot hrc (by rw [hs]; exact hhi) hn, ho.trans (hrc.oldOccs (by rw [hs]; exact hN))⟩
    have e : V = { { s₀ with faces := s.faces } with faces := V.faces } := by rw [← hs]; exact hV
    rw [e]
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hio : ∀ it ∈ r.allItems, s₀.itemOf (rl it) = Item.node (r.slItemFlag it).1 (r.slItemFlag it).2 := by
    intro it hit
    rw [show s₀.itemOf (rl it) = (r.slRr Rc d).itemOf (rl it) from rfl, hrl, Record.slRr_itemOf hI h hit,
      Record.itemOf_eq_slItemFlag]
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hnl : ∀ it ∈ r.allItems, (rl it).node < (r.slProgram d).length := fun it hit => by
    rw [hrl, relabel_node, hms, List.length_append]; have := Record.item_node_lt hI hit; omega
  have hfo : ∀ g ∈ r.slForms₀ d, g.node ≠ (r.slRf₀ d).2.node := by
    intro g hg
    rw [show (r.slRf₀ d).2.node = (r.slW d).2.2 from Record.slFormOf_node r _]
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have hfl : ∀ g ∈ r.slForms₀ d, g.node < (r.slRf₀ d).1.exprs.length := by
    intro g hg
    obtain ⟨src, tgt, hl, -⟩ := hI.formItems g (List.mem_filter.mp hg).1
    show g.node < r.exprs.length
    exact Record.exprLegs_lt hl
  have hc0 : (r.slRf₀ d).2.node < (r.slRf₀ d).1.exprs.length := by
    rw [show (r.slRf₀ d).2.node = (r.slW d).2.2 from Record.slFormOf_node r _]
    obtain ⟨its, hl, -⟩ := hI.contentItems _ hWE.W_mem
    show (r.slW d).2.2 < r.exprs.length
    exact Record.exprLegs_lt hl
  obtain ⟨rs, ta', hch, hfc, htr, hcon, hp, he, hv, hs, hl, ho, ⟨hsh, hno', hoc⟩, hpe, hdarts⟩ :=
    Record.slRot_links (Cat := Cat) (K := K) ops Q hQ hfo hfl hc0 (R := Rc) (s := s₀) hWL hOW hR rfl rfl F₀.typed F₀.covered
      (by rw [Record.slRrE_faceContent]; exact (Record.slFormOf_node r _).symm)
      (Ys := (r.slY₀ d).map rl) (As := (r.slA d).map rl) (Ms := Ms.map rl)
      (by rw [List.map_map]; exact List.map_congr_left fun it hit =>
        hio it (hmemW it (by rw [hread]; simp [hit])))
      (by rw [List.map_map]; exact List.map_congr_left fun it hit =>
        hio it (hmemW it (by rw [hread]; simp [hit])))
      (fun a ha => by obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha; exact hnl it (hmemW it (by rw [hread]; simp [hit])))
      (fun a ha => by obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha; exact hnl it (hmemW it (by rw [hread]; simp [hit])))
      ht F₀.cover ⟨by rfl, hno, Record.OldOccs.refl _ _⟩
  set s₂ := rs.getLastD s₀ with hs₂
  have hreadW : Record.faceReading (s₂.faces.getD iW ([], [], 0)) =
      (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map rl := by
    rw [htr.reading, ← hMs]; simp
  have hlen₀ : s₀.faces.length = r.faces.length := by simp [hs₀, Record.slRrE, Record.slRr, Record.slR]
  have hpermF : ∀ f, (Record.faceReading (s₂.faces.getD f ([], [], 0))).Perm
      (Record.faceReading (s₀.faces.getD f ([], [], 0))) := by
    intro f
    by_cases h₁ : f = iW
    · subst h₁
      rw [htr.reading, ht.reading, List.append_assoc]
      exact List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _))
    · rw [ho f h₁]
  have F₂ : Record.WrapFacts Cat K s₂ := by
    refine Record.wrapFacts_of_faces F₀ hp he hv hs hl hpermF (fun f hf => ?_) hfc
    by_cases h₁ : f = iW
    · subst h₁; exact ⟨_, htr.legs, by rw [htr.reading]; exact htr.words⟩
    · rw [hl] at hf
      obtain ⟨t, ht', hw⟩ := F₀.words f hf
      refine ⟨t, ?_, ?_⟩
      · have e : Record.faceContent s₂ f = Record.faceContent s₀ f := by
          unfold Record.faceContent; rw [ho f h₁]
        rw [e, exprLegs_congr hp he]; exact ht'
      · rw [ho f h₁, hp, Record.itemWord_congr_trees hp hv hs]; exact hw
  have hkeys : ∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound := by
    intro it hit
    have hit' := (Record.allItems_perm_of_faces hl hpermF).subset hit
    have e : s₀.allItems = r.allItems.map rl := by
      unfold Record.allItems
      show (((r.faces.map fun f => (f.1, f.2.1.map (List.map rl), f.2.2))).flatMap fun f => f.2.1.flatten) = _
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun f _ => ?_
      rw [List.map_flatten]
    rw [e] at hit'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit'
    exact relabel_key_lt (key_lt_of_allItems' hx)
  refine ⟨rs, s₂, hch, rfl, F₂, hsh, by rw [hl, hlen₀], hreadW, hcon, ho, ?_, hno', hkeys, hoc⟩
  rw [hdarts, Record.slRrE_getD hWlt]
end RotWrap

section IStage

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r Rc : Record} {d : ℕ}

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}


/-- **The record after the cup of `I`.** -/
theorem Record.slIStage_occs (hI : RunInv K r) (h : SLShape r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hT : Rc.WellTyped K)
    (hWN : ∀ p < Rc.program.length, Rc.program.word p ≠ [])
    (hWL : Cat.WordsListed Rc.program) (hOW : Cat.OldWords Rc.program)
    (hRp : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more)
    (hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {s₂ : Record} (F₂ : Record.WrapFacts Cat K s₂)
    (hshape : s₂ = { r.slRrE Rc d with faces := s₂.faces }) (hflen : s₂.faces.length = r.faces.length)
    (hall : ∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound)
    {loI : Bool} {Pre Mid Post : List RItem}
    (hrd : Record.faceReading (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      cupInOld loI Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post)
    {AI BI : List Item} {x₀ : CExpr P.R.signature} {c₀ n₀ : ℕ}
    (hcon : Record.faceContent s₂ (Section14Record.faceOf r (r.graph.L d)) = c₀)
    (hx₀ : Record.ExpAt Cat K Rc c₀ x₀ (AI ++ BI))
    (hlenAI : (itemsWord Rc.program AI).length = sbItemsLen Rc.program
      (cupInSite loI Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d)))))
    (htin : ∀ it ∈ AI ++ BI, it.InProgram r.program) (hc₀ : c₀ < n₀)
    (hexI : ∀ j (hj : j < (r.sbIPieces d).length), Rc.exprs[n₀ + j]? =
      some ((slNestCups Rc.program (r.sbIPieces d) n₀ c₀ (itemsWord Rc.program AI).length)[j]'(by
        rw [length_slNestCups]; exact hj)))
    (hno : Record.NoOcc Cat K s₂ r.program.length (r.sbParts d).sL.2.length) {N : ℕ} (hN : N ≤ r.program.length) :
    ∃ (rs : List Record) (s₃ : Record), List.IsChain (Record.RunLink Cat K) (s₂ :: rs) ∧
      Record.OldOccs Cat K N s₂ s₃ ∧ rs.getLastD s₂ = s₃ ∧
      Record.WrapFacts Cat K s₃ ∧
      s₃ = { r.slRrE Rc d with vertexTrees := s₃.vertexTrees, faces := s₃.faces } ∧
      s₃.vertexTrees = r.sbRrTrees d ++ r.sbSideCross d ∧ s₃.faces.length = r.faces.length ∧
      Record.faceReading (s₃.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
        cupInNewOpt (r.sbParts d).sI.1 loI Pre Mid
          ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post (2 * r.sbKeyBound) ∧
      Record.faceContent s₃ (Section14Record.faceOf r (r.graph.L d)) =
        (if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1) ∧
      Record.ExpAt Cat K Rc (if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1)
        (Cat.chainE Rc.program x₀ (Cat.cupDatas Rc.program (AI, BI) (r.sbIPieces d) (r.sbIPieces d).length))
        (AI ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ BI) ∧
      Record.NoOcc Cat K s₃ (r.sbParts d).sI.2.length (r.sbParts d).sL.2.length ∧
      (∀ x, x ∈ Record.crossingItems s₃ ↔ x ∈ Record.crossingItems s₂ ∨
        ∃ p, (r.sbParts d).sI.1 = some p ∧ x = (2 * r.sbKeyBound, p)) ∧
      Record.readoutItems s₃ = Record.readoutItems s₂ ∧
      (∀ κ < 2 * r.sbKeyBound, ∀ c, Record.sideDual s₃ κ c = Record.sideDual s₂ κ c) ∧
      (∀ it : RItem, it.key < 2 * r.sbKeyBound → s₃.itemWord it = s₂.itemWord it) ∧
      (∀ it ∈ s₃.allItems, it.key < 2 * r.sbKeyBound + 1) ∧
      (∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) → s₃.faces.getD f ([], [], 0) = s₂.faces.getD f ([], [], 0)) ∧
      (s₃.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 =
        (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 ∧
      (∀ p, (r.sbParts d).sI.1 = some p → s₃.itemWord ⟨2 * r.sbKeyBound, some true, p⟩ = s₂.program.word p ∧
        s₃.itemWord ⟨2 * r.sbKeyBound, some false, p⟩ = WordNode.dualWord (s₂.program.word p) ∧
        s₂.program.word p = ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap
          s₂.itemWord ∧ p < (r.sbParts d).sI.2.length) := by
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  set Mv := (stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d)) with hMv
  have hp : s₂.program = Rc.program := by rw [hshape]; rfl
  have he : s₂.exprs = Rc.exprs := by rw [hshape]; rfl
  have hv : s₂.vertexTrees = r.sbRrTrees d := by rw [hshape]; rfl
  have hfa : iW < s₂.faces.length := by rw [hflen]; exact hWlt
  have hWLs : Cat.WordsListed s₂.program := hp ▸ hWL
  have hOWs : Cat.OldWords s₂.program := hp ▸ hOW
  -- the words of the content cut at the cup
  have hlegs : s₂.exprLegs K (Record.faceContent s₂ iW) = some ([], AI ++ BI) := by
    rw [hcon, exprLegs_congr hp he]; exact hx₀.2
  obtain ⟨t, ht, hw⟩ := F₂.words iW hfa
  rw [hlegs] at ht
  cases ht
  rw [hrd, cupInOld_eq_site] at hw
  obtain ⟨hwA, hwB⟩ := words_cut hw (by rw [slFlatMap_itemWord_length, hp]; exact hlenAI)
  have hslots : Cat.pLen s₂.program (Cat.ports s₂.program AI) =
      (Record.itemSlots Cat s₂ (cupInSite loI Pre Mid Mv)).length := by
    rw [pLen_ports_flatW _ (fun it hit => by
        have := htin it (List.mem_append_left _ hit)
        cases it with
        | node i b =>
          show i < s₂.program.length
          have hi : i < r.program.length := this
          obtain ⟨m, hm⟩ := hRp
          obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
          obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
          rw [hp, hm, hmI, hmr]; simp; omega
        | wire a => trivial),
      hwA, length_flatW_flatMap_itemWord]; rfl
  cases hsI : (r.sbParts d).sI.1 with
  | none =>
    have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
    have hIp : r.sbIPieces d = [] := by rw [Record.sbIPieces_eq, hc]; rfl
    have hMv0 : Mv = [] := by
      have := length_stretchItemsOf (r.sbParts d).I
      rw [hc] at this
      rw [hMv, List.length_eq_zero_iff.mp this]; rfl
    have hside : r.sbSideCross d = [] := by unfold Record.sbSideCross; rw [hsI]
    refine ⟨[], s₂, .singleton _, Record.OldOccs.refl _ _, rfl, F₂, by rw [hshape], by rw [hv, hside, List.append_nil], hflen, ?_, ?_, ?_,
      ?_, fun x => ?_, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun it hit => by have := hall it hit; omega,
      fun _ _ => rfl, rfl, fun p hp' => by simp at hp'⟩
    · rw [hrd]; simp [cupInNewOpt, hMv0]
    · rw [if_pos hIp, hcon]
    · rw [hIp]; simpa [PlusCatalogue.cupDatas, PlusCatalogue.chainE, fwdItems, dualRevItems] using hx₀
    · intro q h₁ h₂ hpos B
      obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
      exact hno q (by rw [hmr, List.length_append] at h₁; omega) h₂ hpos B
    · simp
  | some p =>
    obtain ⟨Hy, hXc, hYw, hpnw, hpI, hlohi⟩ := Record.slWrapI_step (Cat := Cat) hI h hJI hF hT hWN hRp hWlt F₂ hshape
      hflen hall hrd hcon hx₀ hslots htin hc₀ hexI hno hsI
    obtain ⟨H, Cc⟩ := Record.cupWrapIn_data F₂ hK hWLs hOWs Hy
    have hL := Record.cupWrapIn_link F₂ hK hWLs hOWs Hy
    have hlegs' : s₂.exprLegs K (if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1) =
        some ([], (AI, BI).1 ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ (AI, BI).2) := by
      rw [exprLegs_congr hp he]; exact hXc.2
    have F₃ := Record.cupWrapIn_facts F₂ hK hWLs hOWs Hy hlegs' hwA hwB hpnw hYw
    set s₃ := s₂.cupWrapIn iW (cupInNew loI Pre Mid Mv Post (2 * r.sbKeyBound) p)
      (if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1) (2 * r.sbKeyBound) p with hs₃
    have hinv₃ : ∀ t ∈ s₂.rtrees, RTree.invOf (2 * r.sbKeyBound) t = none := by
      intro t ht
      cases hio : RTree.invOf (2 * r.sbKeyBound) t with
      | none => rfl
      | some v =>
        exfalso
        have hk : (2 * r.sbKeyBound) ∈ t.crossingKeys := RTree.invOf_some_mem _ _ hio
        rw [← RTree.crossingKeys_map] at hk
        obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hk
        have hxs : x ∈ Record.crossingItems s₂ := List.mem_flatMap.mpr ⟨t, ht, hx⟩
        obtain ⟨tk₁, -⟩ := Record.slRr_treeFacts hI h Rc hp hv (by rw [hshape]; rfl)
        have := tk₁ x hxs
        omega
    have hno₃ : Record.NoOcc Cat K s₃ (r.sbParts d).sI.2.length (r.sbParts d).sL.2.length :=
      Record.NoOcc.cupSub H Cc (by obtain ⟨m, hm⟩ := hRp; rw [hp, hm, List.length_append]; omega)
        (fun q h₁ h₂ => strDelay_out (by obtain ⟨m, hm⟩ := hRp; rw [hp, hm, List.length_append]; omega)
          (fun hm => by omega))
        (fun q h₁ h₂ hpos B => hno q (by omega) h₂ hpos B)
    have hside : r.sbSideCross d = [(0, RTree.crossing (2 * r.sbKeyBound) p false (.equality .nil))] := by
      unfold Record.sbSideCross; rw [hsI]
    have hrI : r.program.length ≤ (r.sbParts d).sI.2.length := by
      obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d; rw [hmr]; simp
    have hsIL : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by
      obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d; rw [hmI]; simp
    refine ⟨[s₃], s₃, .cons_cons hL (.singleton _), Record.cupWrapIn_oldOccs F₂ hK hWLs hOWs Hy (fun q hq =>
      strDelay_out (by obtain ⟨m, hm⟩ := hRp; rw [hp, hm, List.length_append]; omega) (fun hm => by omega)), rfl, F₃, ?_, ?_, ?_, ?_, ?_, hXc, hno₃, fun x => ?_, ?_,
      fun κ hκ c => ?_, fun it hit => ?_, fun it hit => ?_, fun f hf => ?_, ?_, fun q hq => ?_⟩
    · rw [hs₃]; unfold Record.cupWrapIn; rw [hshape]
    · show s₂.vertexTrees ++ _ = _; rw [hv, hside]
    · rw [hs₃, Record.cupWrapIn_faces_length, hflen]
    · rw [hs₃, Record.cupWrapIn_getD_A s₂ _ _ _ _ _ hfa, faceReading_single]; simp [cupInNewOpt]
    · rw [hs₃, Record.cupWrapIn_content_A s₂ _ _ _ _ _ hfa]
    · rw [Record.cupWrapIn_cross]
      constructor
      · rintro (rfl | hx)
        · exact .inr ⟨p, rfl, rfl⟩
        · exact .inl hx
      · rintro (hx | ⟨q, hq, rfl⟩)
        · exact .inr hx
        · cases hq; exact .inl rfl
    · rw [hs₃, Record.cupWrapIn_reads]
    · rw [hs₃, Record.cupWrapIn_sideDual_ne s₂ _ _ _ _ _ (by omega) c]
    · exact Record.cupWrapIn_itemWord_ne s₂ _ _ _ _ _ (by omega)
    · have hp' := (Record.cupWrapIn_allItems (K₀ := 2 * r.sbKeyBound) (Y := p)
        (c' := if r.sbIPieces d = [] then c₀ else n₀ + (r.sbIPieces d).length - 1) hfa hrd).subset hit
      rcases List.mem_append.mp hp' with h' | h'
      · have := hall it h'; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl <;> (simp only; omega)
    · rw [hs₃, Record.cupWrapIn_getD_O s₂ _ _ _ _ _ hf]
    · rw [hs₃, Record.cupWrapIn_getD_A s₂ _ _ _ _ _ hfa]
    · cases hq
      refine ⟨?_, ?_, hYw, hpI⟩
      · unfold Record.itemWord
        rw [Record.cupWrapIn_invOf_self s₂ _ _ _ _ _ hinv₃]; rfl
      · unfold Record.itemWord
        rw [Record.cupWrapIn_invOf_self s₂ _ _ _ _ _ hinv₃]; rfl
end IStage

section Cup

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}


variable {r Rc : Record} {d : ℕ} {lo : Bool} {Q₁ Q₂ Q₃ : List RItem} {TL₁ TL₂ : List Item}
  {x₁ : CExpr P.R.signature}


/-- **The cup of a tree of the left side** with a string keeps the runs of the diagram and the record between two
steps. -/
theorem Record.SlLeftState.cup_occs (hI : RunInv K r) (h : SLShape r d)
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
    (hf : f.1 = false) {Y : ℕ} (hY : (pushAll ws f.2.contour).1 = some Y) {N : ℕ} (hN : N ≤ r.program.length) :
    ∃ s₃ : Record, Record.RunLink Cat K s s₃ ∧ Record.OldOccs Cat K N s s₃ ∧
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
  have hrI : r.program.length ≤ (r.sbParts d).sI.2.length := by
    obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d; rw [hmr]; simp
  have hsIL : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by
    obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d; rw [hmI]; simp
  have hrws : r.program.length ≤ ws.length := by
    obtain ⟨m', hm'⟩ := st.wsExt; have := congrArg List.length hm'; rw [List.length_append] at this; omega
  refine ⟨s₃, hL, Record.cupWrapIn_oldOccs st.wf hK hWLs hOWs Hy (fun q hq =>
    strDelay_out (by rw [hp, hmRc, List.length_append]; omega) (fun hm => by omega)), ?_⟩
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
theorem Record.SlLeftState.run_occs (hI : RunInv K r) (h : SLShape r d)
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
    (hx₁ : Record.ExpAt Cat K Rc c₁ x₁ (TL₁ ++ TL₂)) {N : ℕ} (hN : N ≤ r.program.length) :
    ∀ (fs : List (Bool × RTree)) (ws : WordProgram) (k : ℕ) (Prev : List ℕ) (A₁ B₁ N₂ : List RItem)
      (CrD : List (ℕ × RTree)) (s : Record),
    Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws k Prev A₁ B₁ N₂ CrD →
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (s :: rs) ∧ Record.OldOccs Cat K N s (rs.getLastD s) ∧
      Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ (rs.getLastD s) [] (leftNodes ws fs).2
        (k + (leftNodes ws fs).1.length) (Prev ++ leftPieces ws fs)
        (A₁ ++ ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length) (leftNodes ws fs).1 ++ B₁)
        (N₂ ++ nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) fs
          (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length) (leftNodes ws fs).1)
        (CrD ++ crossCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length)
          (leftNodes ws fs).1)
  | [], ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    refine ⟨[], .singleton s, Record.OldOccs.refl _ _, ?_⟩
    simpa [leftNodes, leftPieces, farCup, nearCup, crossCup] using st
  | f :: fs, ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    by_cases hf : f.1 = true
    · obtain ⟨rs, hch, hoc, stf⟩ := Record.SlLeftState.run_occs hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁ hN
        fs ws k Prev A₁ B₁ (N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))) CrD s (st.shaded hf)
      refine ⟨rs, hch, hoc, ?_⟩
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
        obtain ⟨rs, hch, hoc, stf⟩ := Record.SlLeftState.run_occs hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁ hN
          fs ws (k + 1) Prev A₁ B₁ N₂ CrD s (st.empty hf' hY)
        refine ⟨rs, hch, hoc, ?_⟩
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
        obtain ⟨s₃, hL, hoc₃, st₃⟩ := st.cup_occs hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁ hf' hY hN
        obtain ⟨rs, hch, hoc, stf⟩ := Record.SlLeftState.run_occs hI h hJI hF hK hT hWN hWL hOW hRp hWlt hc₁ hexL hx₁ hN
          fs _ (k + 1) _ _ _ _ _ s₃ st₃
        refine ⟨s₃ :: rs, .cons_cons hL hch, by rw [List.getLastD_cons]; exact hoc₃.trans hoc, ?_⟩
        rw [List.getLastD_cons, hln, hY, leftPieces_cons_left ws f fs hf']
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using stf
end Cup

section Finish

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}


variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r R : Record} {d : ℕ}


/-- **From the record after the cups of the trees of the left side to the record before the box**: a record with the
same diagram as the record with the sides of the new keys exchanged, then the exchange; the record before the box has
the facts of the row. -/
theorem Record.slPreBox_finish_occs (hI : RunInv K r) (h : SLShape r d)
    (hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems)
    {lo : Bool} {Q₁ Q₂ Q₃ : List RItem} {TL₁ TL₂ : List Item} {x₁ : CExpr P.R.signature} {n₁ c₁ : ℕ}
    {s : Record} {ws : WordProgram} {k : ℕ}
    (st : Record.SlLeftState Cat K r (r.slCupR ops R d) d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s [] ws k
      (r.sbLeftPieces d) ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
      (nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
      (r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1))
    (hidx : (if r.sbLeftPieces d = [] then c₁ else n₁ + (r.sbLeftPieces d).length - 1) = (r.slCupExprs ops R d).2)
    (hflip : (r.slPreRead d).map (flipItem (r.sbNewKeys d)) =
      slLeftRead lo Q₁ Q₂ Q₃ ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
        (nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) [])
    (hQ : ∀ it ∈ Q₁ ++ Q₂ ++ Q₃, it.key ∈ r.sbNewKeys d → it ∈ r.sbSide2b d true ++ r.sbSide2b d false) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (s :: rs) ∧ rs.getLastD s = r.slPreBox ops R d ∧
      (∀ N, Record.OldOccs Cat K N s (r.slPreBox ops R d)) ∧
      Record.WrapFacts Cat K (r.slPreBox ops R d) := by
  set S := r.sbNewKeys d with hSdef
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  have hp := st.prog
  have he := st.exprs
  have hfa : iW < s.faces.length := by rw [st.flen]; exact hWlt
  -- the keys
  have hT : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d := by
    refine leftTaken_sub_keys _ _ ?_
    rw [Record.sbLeftKeys, List.length_map, List.length_range]
    exact (leftNodes_length _ _).2.symm.le
  obtain ⟨tk₁, -⟩ := Record.slRr_treeFacts hI h R (s := r.slRr R d) rfl rfl rfl
  have hKI : ∀ t : RTree, ∀ x ∈ t.crossingsKI, ∃ y ∈ t.crossingsKN, y.1 = x.1 := by
    intro t x hx
    have hk : x.1 ∈ t.crossingsKN.map Prod.fst := by
      rw [← RTree.crossingsKI_map_fst]; exact List.mem_map_of_mem hx
    exact List.mem_map.mp hk
  have hX : ∀ x ∈ (r.sbRrTrees d).map Prod.snd |>.flatMap RTree.crossingsKI, x.1 < 2 * r.sbKeyBound := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hy1⟩ := hKI t x hx
    rw [← hy1]
    exact tk₁ y (List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, hy⟩)
  have hZ : ∀ x ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI,
      x.1 < 2 * r.sbKeyBound := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hy1⟩ := hKI t x hx
    rw [← hy1]
    exact tk₁ y (List.mem_flatMap.mpr ⟨t, List.mem_append_right _ ht, hy⟩)
  have hFl := Record.slPreFlip_flip ops (R := R) hX hZ hT
  have hS2 : ∀ κ' ∈ S, 2 * r.sbKeyBound ≤ κ' := by
    intro κ' hκ'
    simp only [hSdef, Record.sbNewKeys, Record.sbLeftKeys, List.mem_cons, List.mem_map, List.mem_range] at hκ'
    rcases hκ' with rfl | ⟨i, -, rfl⟩ <;> omega
  have hold : ∀ it ∈ r.allItems, (rl it).key ∉ S := fun it hit hm => by
    have h1 := hS2 _ hm
    have h2 : (rl it).key < 2 * r.sbKeyBound :=
      relabel_key_lt (B := r.sbKeyBound) (N := r.sbRrKeys d) (key_lt_of_allItems' hit)
    omega
  have hfaceItem : ∀ f < r.faces.length, ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it ∈ r.allItems :=
    fun f hf it hit => List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _,
      (faceReading_mem_iff _ _).mp hit⟩
  have hgetF : ∀ f, (r.slPreFlip ops R d).faces.getD f ([], [], 0) =
      Record.flipFace S ((r.slPreBox ops R d).faces.getD f ([], [], 0)) := by
    intro f
    show ((r.slPreBox ops R d).faces.map _).getD f _ = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (r.slPreBox ops R d).faces[f]? <;> rfl
  have hreadFlip : ∀ g, Record.faceReading (Record.flipFace S g) = (Record.faceReading g).map (flipItem S) := by
    intro g; simp [Record.flipFace, Record.faceReading, List.map_flatten, List.map_reverse]
  have hoth : ∀ f, f ≠ iW → s.faces.getD f ([], [], 0) = (r.slRrE R d).faces.getD f ([], [], 0) := fun f hf =>
    st.others f hf
  have hlenB : (r.slPreBox ops R d).faces.length = r.faces.length := Record.slPreBox_faces_length ops r R d
  have hc' : ∀ f, Record.faceContent (r.slPreFlip ops R d) f = Record.faceContent s f := by
    intro f
    unfold Record.faceContent
    rw [hgetF]
    by_cases h₁ : f = iW
    · subst h₁
      rw [Record.slPreBox_getD_W ops r R d hWlt]
      have := st.node
      unfold Record.faceContent at this
      rw [this, hidx]; rfl
    · rw [Record.slPreBox_getD_O ops r R d h₁, hoth f h₁]; rfl
  have hr' : ∀ f, Record.faceReading ((r.slPreFlip ops R d).faces.getD f ([], [], 0)) =
      Record.faceReading (s.faces.getD f ([], [], 0)) := by
    intro f
    rw [hgetF, hreadFlip]
    by_cases h₁ : f = iW
    · subst h₁
      rw [Record.slPreBox_getD_W ops r R d hWlt, faceReading_single, st.rd, hflip]
      simp [stretchItemsOf]
    · rw [Record.slPreBox_getD_O ops r R d h₁, hoth f h₁]
      by_cases hf : f < r.faces.length
      · rw [Record.slRrE_getD hf, faceReading_mapItems, List.map_map]
        refine List.map_congr_left fun it hit => flipItem_of_not_mem (hold it (hfaceItem f hf it hit))
      · rw [List.getD_eq_default _ _ (by simp [Record.slRrE, Record.slRr, Record.slR]; omega)]
        simp [Record.faceReading]
  have SD : Record.SameDiagram Cat K s (r.slPreFlip ops R d) :=
    Record.sameDiagram_of_faces (by rw [hp]; rfl) (by rw [he]; rfl)
      (by rw [st.vtrees]; rfl) (by rw [st.stretches]; rfl)
      (by show ((r.slPreBox ops R d).faces.map _).length = _; rw [List.length_map, hlenB, st.flen]) hc' hr'
  have hch : List.IsChain (Record.RunLink Cat K) (s :: [r.slPreFlip ops R d, r.slPreBox ops R d]) :=
    .cons_cons (Record.RunLink.same SD) (.cons_cons (Record.FlipItems.runLink hFl) (.singleton _))
  -- the facts of the row
  have hpF : (r.slPreFlip ops R d).program = s.program := by rw [hp]; rfl
  have heF : (r.slPreFlip ops R d).exprs = s.exprs := by rw [he]; rfl
  have hvtF : (r.slPreFlip ops R d).vertexTrees = s.vertexTrees := by rw [st.vtrees]; rfl
  have hstF : (r.slPreFlip ops R d).stretches = s.stretches := by rw [st.stretches]; rfl
  have hlenF : (r.slPreFlip ops R d).faces.length = s.faces.length := SD.len
  have FpF : Record.WrapFacts Cat K (r.slPreFlip ops R d) := by
    refine Record.wrapFacts_of_faces st.wf hpF heF hvtF hstF hlenF
      (fun f => by rw [hr' f]) (fun f hf => ?_) (SD.face_cover (fun f => ?_) st.wf.cover)
    · obtain ⟨t, ht, hw⟩ := st.wf.words f (by rw [← hlenF]; exact hf)
      refine ⟨t, by rw [hc' f, exprLegs_congr (V := r.slPreFlip ops R d) (s := s) hpF heF]; exact ht, ?_⟩
      rw [hr' f, Record.itemWord_congr_trees (s := s) (s' := r.slPreFlip ops R d) hpF hvtF hstF, hpF]
      exact hw
    · rw [hc' f, exprLegs_congr (V := r.slPreFlip ops R d) (s := s) hpF heF]
  have hinvF : ∀ κ v, (κ, v) ∈ ((r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map
      Prod.snd).flatMap RTree.crossingsKI → ((Record.crossingInvs (r.slPreFlip ops R d)).lookup κ).isSome := by
    intro κ v hm
    refine Option.isSome_iff_ne_none.mpr (lookup_ne_none_of_mem (v := v) ?_)
    unfold Record.crossingInvs
    rw [Record.trees_split]
    simp only [Record.slPreFlip, Record.slPreBox, Record.slRrE, Record.slRr, Record.slR, Record.stretchTrees,
      List.map_append, List.flatMap_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by simpa [List.flatMap_append] using hm))
  have hside2b : ∀ it ∈ r.sbSide2b d true ++ r.sbSide2b d false,
      ((Record.crossingInvs (r.slPreFlip ops R d)).lookup it.key).isSome := by
    intro it hit
    unfold Record.sbSide2b at hit
    cases hsI : (r.sbParts d).sI.1 with
    | none => rw [hsI] at hit; simp at hit
    | some p =>
      rw [hsI] at hit
      have hk : it.key = 2 * r.sbKeyBound := by
        simp only [List.mem_append, List.mem_singleton] at hit
        rcases hit with rfl | rfl <;> rfl
      rw [hk]
      refine hinvF _ false ?_
      unfold Record.sbSideCross; rw [hsI]; simp [RTree.crossingsKI]
  have hS : ∀ it ∈ (r.slPreFlip ops R d).allItems, it.key ∈ S → it.side.isSome →
      ((Record.crossingInvs (r.slPreFlip ops R d)).lookup it.key).isSome := by
    intro it hit hk _
    obtain ⟨f, hf, hit⟩ := (mem_allItems_faces _ it).mp hit
    rw [hr' f] at hit
    by_cases h₁ : f = iW
    · rw [h₁, st.rd] at hit
      have hit' : it ∈ Q₁ ++ Q₂ ++ Q₃ ∨ it ∈ (r.sbLeftItems d).map rl ∨
          it ∈ farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ∨
          it ∈ nearCup rl (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := by
        simp only [stretchItemsOf, List.flatMap_nil, List.map_nil] at hit
        cases lo <;> simp only [slLeftRead, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.append_nil] at hit <;>
          simp only [List.mem_append] <;> tauto
      rcases hit' with hit | hit | hit | hit
      · exact hside2b it (hQ it hit hk)
      · exfalso
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
        refine hold it₀ ?_ hk
        unfold Record.sbLeftItems at hit₀
        obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hit₀
        exact hJI it₀ (List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hg'⟩)
      · obtain ⟨v, hv⟩ := farCup_cross _ _ _ it hit
        exact hinvF _ v (by simp only [List.map_append, List.flatMap_append]; exact List.mem_append_right _ hv)
      · rcases nearCup_cross _ _ _ _ it hit with ⟨g, hg, it₀, hit₀, rfl⟩ | ⟨v, hv⟩
        · exfalso; exact hold it₀ (hJI it₀ (List.mem_flatMap.mpr ⟨g, hg, hit₀⟩)) hk
        · exact hinvF _ v (by simp only [List.map_append, List.flatMap_append]; exact List.mem_append_right _ hv)
    · rw [hoth f h₁] at hit
      exfalso
      have hfr : f < r.faces.length := by rw [← st.flen, ← hlenF]; exact hf
      rw [Record.slRrE_getD hfr, faceReading_mapItems] at hit
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
      exact hold it₀ (hfaceItem f hfr it₀ hit₀) hk
  exact ⟨_, hch, rfl, fun N => SD.oldOccs.trans hFl.oldOccs, hFl.wrapFacts FpF hS⟩
end Finish

section Core

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r : Record} {d : ℕ}

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)


/-- **The row up to the record before the box**, given the readings of `W` along the row and the cuts of the target
items. -/
theorem Record.slPreBox_row_core_occs (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hI : RunInv K r) (h : SLShape r d) (hWE : SLWEnds r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems) (hcovr : Record.Covered Cat K r)
    {R : Record} (hIR : RunInv K R) (hcovR : Record.Covered Cat K R) (hR₂ : (r.slRf₂ ops d).1.Extends R)
    (hRpL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
    (hFC₀ : FaceCover Cat K (r.slRrE (r.slCupR ops R d) d))
    {loI loL : Bool} {Pre Mid Post Q₁ Q₂ Q₃ : List RItem} {AI BI AL BL : List Item}
    (hrd₂ : (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d)) =
      cupInOld loI Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post)
    (hnew : cupInNewOpt (r.sbParts d).sI.1 loI Pre Mid
        ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) Post (2 * r.sbKeyBound) =
      slLeftRead loL Q₁ Q₂ Q₃ [] [] [] ((stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d))))
    (hlegs : R.exprLegs K (r.slRf₂ ops d).2.node = some ([], AI ++ BI))
    (hpI : (itemsWord R.program AI).length = r.slPosI R d)
    (hlenAI : (itemsWord R.program AI).length = sbItemsLen R.program
      (cupInSite loI Pre Mid ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d)))))
    (hLL : AL ++ BL = AI ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ BI)
    (hpL : (itemsWord R.program AL).length = r.slPosL R d)
    (hlenAL : (itemsWord R.program AL).length = sbItemsLen R.program
      (slLeftSite loL Q₁ Q₂ [] [] ((stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d)))))
    (htin : ∀ it ∈ AI ++ BI, it.InProgram r.program)
    (hpcs : ∀ q ∈ r.sbIPieces d, q < (r.sbParts d).sI.2.length)
    (hpcsL : ∀ q ∈ r.sbLeftPieces d, q < (r.sbParts d).sL.2.length)
    (hflip : (r.slPreRead d).map (flipItem (r.sbNewKeys d)) =
      slLeftRead loL Q₁ Q₂ Q₃ ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
        (nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) [])
    (hQ : ∀ it ∈ Q₁ ++ Q₂ ++ Q₃, it.key ∈ r.sbNewKeys d → it ∈ r.sbSide2b d true ++ r.sbSide2b d false)
    {N : ℕ} (hN : N ≤ r.program.length) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slRrE (r.slCupR ops R d) d :: rs) ∧
      rs.getLastD (r.slRrE (r.slCupR ops R d) d) = r.slPreBox ops R d ∧
      Record.OldOccs Cat K N (r.slRrE (r.slCupR ops R d) d) (r.slPreBox ops R d) ∧
      Record.WrapFacts Cat K (r.slPreBox ops R d) := by
  set Rc := r.slCupR ops R d with hRc
  set c₀ := (r.slRf₂ ops d).2.node with hc₀def
  have hWlt := hWE.W_lt
  have hO : OldExprs K R := ⟨hIR.backward, hIR.exprsBelow, hIR.typed, hK⟩
  have hc₀ : c₀ < R.exprs.length := Record.exprLegs_lt hlegs
  obtain ⟨mL, hmL⟩ := hRpL
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
  obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
  have hsIsL : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [hmI]; simp
  have hRlen : (r.sbParts d).sL.2.length ≤ R.program.length := by rw [hmL]; simp
  have hrR : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr]; simp
  have hinR : ∀ it ∈ AL ++ BL, it.InProgram R.program := by
    intro it hit
    rw [hLL] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((hit | hit) | hit) | hit
    · have := htin it (List.mem_append_left _ hit)
      cases it with
      | node i b => show i < R.program.length; have : i < r.program.length := this; omega
      | wire a => trivial
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
      show q < R.program.length; have := hpcs q hq; omega
    · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
      obtain ⟨q, hq, rfl⟩ := hit
      show q < R.program.length; have := hpcs q hq; omega
    · have := htin it (List.mem_append_right _ hit)
      cases it with
      | node i b => show i < R.program.length; have : i < r.program.length := this; omega
      | wire a => trivial
  obtain ⟨hORc, hlenRc, hpRc, heRc⟩ := Record.slCupR_oldExprs ops (r := r) (d := d) hO hIR.wordsNonempty hc₀ hlegs hpI
    hLL hpL hinR (fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · have := hpcs q hq; omega
      · have := hpcsL q hq; omega)
  have hcovRc : Record.Covered Cat K Rc := by
    intro e he
    rw [heRc] at he
    show Cat.NodeCovered Rc.program K e
    rw [hpRc]
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact hcovR e he
    · obtain ⟨q, hq, a, i, rfl⟩ := slNestCups_mem _ _ _ _ _ e he
      show q < R.program.length; have := hpcs q hq; omega
    · obtain ⟨q, hq, a, i, rfl⟩ := slNestCups_mem _ _ _ _ _ e he
      show q < R.program.length; have := hpcsL q hq; omega
  have hERc : R.Extends Rc := ⟨⟨[], by rw [hpRc, List.append_nil]⟩, ⟨_, by rw [heRc, List.append_assoc]⟩⟩
  have hEr : r.Extends Rc := by
    obtain ⟨mR, hmR⟩ := hR₂.program
    obtain ⟨eR, heR⟩ := hR₂.exprs
    have h₀ : r.Extends (r.slRf₂ ops d).1 :=
      slExt_trans (program_extends' r (r.slProgram d) (Record.slProgram_extends hI d))
        (show (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 from
          slExt_trans (slRotItems_extends ops _ (r.slRf₀ d)) (slRotItems_extends ops _ _))
    exact slExt_trans h₀ (slExt_trans hR₂ hERc)
  have hRc₂ : (r.slRf₂ ops d).1.Extends Rc := slExt_trans hR₂ hERc
  have hWNc : ∀ p < Rc.program.length, Rc.program.word p ≠ [] := by rw [hpRc]; exact hIR.wordsNonempty
  have hRpc : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more := ⟨mL, by rw [hpRc, hmL]⟩
  -- the start of the row
  have F₀ := Record.slRrE_wrapFacts (Cat := Cat) hI h hK hORc hcovRc hEr hFC₀
  have hfl0 : 0 < r.faces.length := by omega
  have hno₀ := Record.slRrE_noOcc (Cat := Cat) (d := d) hI h hCat hNew hK hF hORc.backward hcovr hEr hfl0
  -- the rotations
  obtain ⟨rs₁, s₂, hch₁, hl₁, F₂, hsh₂, hfl₂, hrd₂', hcon₂, hoth₂, hdarts₂, hno₂, hall₂, O₁⟩ :=
    Record.slRot_wrap_occs (Cat := Cat) ops hI h hWE hK (hWL _) (hOW _) F₀ hEr hRc₂ hno₀ le_rfl
      (N := N) (by show N ≤ Rc.program.length; obtain ⟨m, hm⟩ := hRpc; rw [hm, List.length_append]; omega)
  rw [hrd₂] at hrd₂'
  -- the cup of `I`
  have hlegsc : Rc.exprLegs K c₀ = some ([], AI ++ BI) := by
    rw [exprLegs_extend hK hERc hIR.backward hIR.exprsBelow (itemsOn_of_wellTyped hIR.typed) _ hc₀]; exact hlegs
  obtain ⟨x₀, hx₀⟩ := Record.plusAt_some (Cat := Cat) (hWL _) (hOW _) hORc.typed hcovRc hlegsc
  have hexI : ∀ j (hj : j < (r.sbIPieces d).length), Rc.exprs[R.exprs.length + j]? =
      some ((slNestCups Rc.program (r.sbIPieces d) R.exprs.length c₀ (itemsWord Rc.program AI).length)[j]'(by
        rw [length_slNestCups]; exact hj)) := by
    intro j hj
    rw [heRc, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_slNestCups]; exact hj), List.getElem?_eq_getElem, hpRc, hpI]
  obtain ⟨rs₂, s₃, hch₂, O₂, hl₂, F₃, hsh₃, hvt₃, hfl₃, hrd₃, hcon₃, hx₁, hno₃, hcr₃, hrdI₃, hsd₃, hiw₃, hkeys₃, hoth₃,
    hdarts₃, -⟩ :=
    Record.slIStage_occs (Cat := Cat) hI h hJI hF hK hORc.typed hWNc (hWL _) (hOW _) hRpc hWlt F₂ hsh₂ hfl₂ hall₂ hrd₂'
      hcon₂ ⟨hx₀, hlegsc⟩ (by rw [hpRc]; exact hlenAI) htin (show c₀ < R.exprs.length from hc₀) hexI
      (by intro q h₁ h₂ hpos B; exact hno₂ q h₁ (by rw [hpRc]; omega) hpos B) hN
  rw [hnew] at hrd₃
  -- the cups of the trees of the left side
  set n₁ := R.exprs.length + (r.sbIPieces d).length with hn₁
  set c₁ := (if r.sbIPieces d = [] then c₀ else R.exprs.length + (r.sbIPieces d).length - 1) with hc₁
  rw [← hLL] at hx₁
  have st₀ := Record.slLeft_init (Cat := Cat) (n₁ := n₁) hI h hRpc hsh₂ hoth₂ hdarts₂ F₃ hsh₃ hvt₃ hfl₃ hrd₃ hcon₃ hx₁
    (by rw [hpRc]; exact hlenAL)
    (fun it hit => by
      rw [hLL] at hit
      simp only [List.mem_append] at hit
      rcases hit with ((hit | hit) | hit) | hit
      · have := htin it (List.mem_append_left _ hit)
        cases it with
        | node i b => show i < (r.sbParts d).sI.2.length; have : i < r.program.length := this; omega
        | wire a => trivial
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit; exact hpcs q hq
      · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
        obtain ⟨q, hq, rfl⟩ := hit; exact hpcs q hq
      · have := htin it (List.mem_append_right _ hit)
        cases it with
        | node i b => show i < (r.sbParts d).sI.2.length; have : i < r.program.length := this; omega
        | wire a => trivial)
    hno₃ hcr₃ hrdI₃ hsd₃ hiw₃ hkeys₃ hoth₃ hdarts₃ hWlt
  have hc₁n₁ : c₁ < n₁ := by
    rw [hc₁, hn₁]; split
    · omega
    · rename_i hne; have := List.length_pos_of_ne_nil hne; omega
  have hexL : ∀ j (hj : j < (r.sbLeftPieces d).length), Rc.exprs[n₁ + j]? =
      some ((slNestCups Rc.program (r.sbLeftPieces d) n₁ c₁ (itemsWord Rc.program AL).length)[j]'(by
        rw [length_slNestCups]; exact hj)) := by
    intro j hj
    rw [heRc, List.getElem?_append_right (by simp [length_slNestCups]; omega)]
    simp only [List.length_append, length_slNestCups]
    rw [show n₁ + j - (R.exprs.length + (r.sbIPieces d).length) = j by omega, List.getElem?_eq_getElem, hpRc, hpL]
  obtain ⟨rs₃, hch₃, O₃, stF⟩ := Record.SlLeftState.run_occs (Cat := Cat) hI h hJI hF hK hORc.typed hWNc (hWL _) (hOW _) hRpc hWlt
    hc₁n₁ hexL hx₁ hN _ _ _ _ _ _ _ _ _ st₀
  have key : leftKeysAt (2 * r.sbKeyBound + 1 + 0) (leftNodes (r.sbParts d).sI.2 (r.sbJI d)).1.length =
      r.sbLeftKeys d := by
    simp [leftKeysAt, Record.sbLeftKeys]; rfl
  rw [key, List.nil_append, List.nil_append, List.nil_append, List.append_nil] at stF
  obtain ⟨rs₄, hch₄, hl₄, O₄, FpB⟩ := Record.slPreBox_finish_occs ops (R := R) hI h hWlt hJI (st := stF) (by
      simp only [Record.slCupExprs, slCupWrite, hc₁, hn₁, length_slNestCups, List.length_append]; rfl)
    hflip hQ
  -- the whole row
  obtain ⟨c₁₂, l₁₂⟩ := links_append hch₁ (by rw [hl₁]; exact hch₂)
  obtain ⟨c₁₃, l₁₃⟩ := links_append c₁₂ (by rw [l₁₂, hl₁, hl₂]; exact hch₃)
  obtain ⟨c₁₄, l₁₄⟩ := links_append c₁₃ (by rw [l₁₃, l₁₂, hl₁, hl₂]; exact hch₄)
  exact ⟨_, c₁₄, by rw [l₁₄, l₁₃, l₁₂, hl₁, hl₂, hl₄], O₁.trans (O₂.trans (O₃.trans (O₄ N))), FpB⟩
end Core

section Holds


variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)


/-- **The row up to the record before the box, with the facts of the row there**, at a record of the run. -/
theorem slPreBox_row_holds_occs (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') {N : ℕ} (hN : N ≤ r.program.length) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slRrE (r.slCupR ops r' d) d :: rs) ∧
      rs.getLastD (r.slRrE (r.slCupR ops r' d) d) = r.slPreBox ops r' d ∧
      Record.OldOccs Cat K N (r.slRrE (r.slCupR ops r' d) d) (r.slPreBox ops r' d) ∧
      Record.WrapFacts Cat K (r.slPreBox ops r' d) := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  obtain ⟨hsF, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRL hFF
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hMsMem : ∀ it, it ∈ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d → it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by rw [hMs]; exact hit
    simp only [List.mem_append] at this ⊢; tauto
  have hBA : ∀ it ∈ r.slBs d ++ r.slA d, it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    rcases List.mem_append.mp hit with hit | hit
    · have : it ∈ Ms ++ r.slY₀ d := by rw [hMs]; simp [hit]
      simp only [List.mem_append] at this ⊢; tauto
    · simp [hit]
  have hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems := by
    intro it hit
    apply hBA
    have e : stretchItemsOf (r.sbJI d) = stretchItemsOf (r.sbParts d).J ++ stretchItemsOf (r.sbParts d).I := by
      simp [stretchItemsOf, List.flatMap_append]
    rw [e] at hit
    cases hs : r.graph.slSide d
    · obtain ⟨e1, e2⟩ := hsF hs; rw [e1, e2]; simp only [List.mem_append] at hit ⊢; tauto
    · obtain ⟨e1, e2⟩ := hsT hs; rw [e1, e2]; simp only [List.mem_append] at hit ⊢; tauto
  -- the record after the move
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hPE : Cat.ProgExt r.program (r.slProgram d) := by
    rw [hms]; exact ⟨hCat _ ms hI.backward, ⟨ms, rfl⟩, hI.backward⟩
  have hcovr : Record.Covered Cat K r := fun e he =>
    PlusCatalogue.nodeCovered_prefix Cat hPE K hK e (hI.exprsBelow e he) (hPG.covered e he)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  obtain ⟨-, -, -, ⟨mLL, hmLL⟩⟩ := Record.sb_sLL_spec hI d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more :=
    ⟨mLL ++ mh ++ mp ++ m₂, by
      rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh, hmLL]; simp⟩
  -- the cuts of the target items
  obtain ⟨T₁, T₂, hlT, hT₁, hT₂, htin⟩ := Record.slRf₂_cut ops hK hI hWE hI'.typed hI'.wordsNonempty hR₂
  have hfwd := Record.sbIPieces_letters (r := r) (d := d) hI (ws := r'.program)
    (by obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d; obtain ⟨m, hm⟩ := hRpL; exact ⟨mI ++ m, by rw [hm, hmI]; simp⟩)
  have hdual : (itemsWord r'.program (dualRevItems (r.sbIPieces d))).length =
      (itemsWord r'.program (fwdItems (r.sbIPieces d))).length := by
    rw [itemsWord_dualRevItems', dualWord_length]
  have hside : ∀ c, sbItemsLen r'.program (r.sbSide2b d c) = sbItemsLen r'.program (stretchItemsOf (r.sbParts d).I) := by
    intro c
    unfold Record.sbSide2b
    cases hsI : (r.sbParts d).sI.1 with
    | none =>
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have := length_stretchItemsOf (r.sbParts d).I
      rw [hc] at this
      rw [List.length_eq_zero_iff.mp this]
    | some p =>
      simp only [sbItemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Record.sI_word_letters hI
        (by obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d; obtain ⟨m, hm⟩ := hRpL; exact ⟨mI ++ m, by rw [hm, hmI]; simp⟩) hsI
  obtain ⟨hfold, hsideF, hfarF, hnearF, hnot, hsideK⟩ := Record.slFlip_blocks hI h hJI
  -- the pieces
  have hpcs : ∀ q ∈ r.sbIPieces d, q < (r.sbParts d).sI.2.length := by
    intro q hq
    have hlb : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
    have hF2 := pushAllPieces_forall₂ hI.backward _ hlb (ws' := (r.sbParts d).sI.2) ⟨[], by rw [List.append_nil]; rfl⟩
    rw [Record.sbIPieces_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (List.forall₂_iff_get.mp hF2).2 i hi (by rw [← (List.forall₂_iff_get.mp hF2).1]; exact hi) |>.1
  have hpcsL : ∀ q ∈ r.sbLeftPieces d, q < (r.sbParts d).sL.2.length := by
    intro q hq
    obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
    have hbL : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
        x.1 < (r.sbParts d).sI.2.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx
      rw [e₁, List.length_append]; omega
    have hF2 := leftPieces_forall₂ _ hB₁ hbL (ws' := (r.sbParts d).sL.2) ⟨[], by rw [List.append_nil]; rfl⟩
    rw [Record.sbLeftPieces_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (List.forall₂_iff_get.mp hF2).2 i hi (by rw [← (List.forall₂_iff_get.mp hF2).1]; exact hi) |>.1
  -- the cover of the faces at the start of the row
  have hRp : ∃ more, (r.slCupR ops r' d).program = r.slProgram d ++ more := ⟨_, hm₂⟩
  have hRe : ∃ new, (r.slCupR ops r' d).exprs = r.exprs ++ new := by
    obtain ⟨n₂, hn₂⟩ := (slExt_trans hE₀₂ hR₂).exprs
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
      ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
    exact ⟨n₂ ++ n₃, by show (r.slCupExprs ops r' d).1 = _; rw [hn₃, hn₂, List.append_assoc]; rfl⟩
  obtain ⟨-, hFC₀, -⟩ := Record.slHead_links (Cat := Cat) hI h hCat hNew hK htr (Record.slGrow_growInv hK hI hon d)
    hPG hFCG hRp hRe hI'.backward (lt_of_le_of_lt (Nat.zero_le _) hWE.W_lt)
  -- the two sides
  cases hs : r.graph.slSide d
  · obtain ⟨eB, eA⟩ := hsF hs
    have hpos : r.slPosI r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d) ∧
        r.slPosL r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d) := by
      simp [Record.slPosI, Record.slPosL, hs]
    refine Record.slPreBox_row_core_occs ops (Cat := Cat) (hN := hN) hCat hNew hK hF hWL hOW hI h hWE hJI hcovr hI' hcov' hR₂ hRpL hFC₀
      (loI := false) (loL := true) (Pre := (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (Mid := (r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (Post := [])
      (Q₁ := (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
      (Q₂ := (r.slSegR d ++ r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (Q₃ := r.sbSide2b d false)
      (AI := T₁ ++ T₂) (BI := []) (AL := T₁)
      (BL := T₂ ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d))
      ?_ ?_ (by simpa using hlT) ?_ ?_ (by simp) ?_ ?_ (by simpa using htin) hpcs hpcsL ?_ ?_
    · rw [eB]; simp [cupInOld]
    · rw [eA]
      unfold cupInNewOpt
      cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
        have hI0 : stretchItemsOf (r.sbParts d).I = [] := by
          have := length_stretchItemsOf (r.sbParts d).I
          rw [hc] at this; exact List.length_eq_zero_iff.mp this
        have hs0 : ∀ c, r.sbSide2b d c = [] := fun c => by unfold Record.sbSide2b; rw [hsI]
        have hI0' : (r.sbParts d).I.flatMap (fun f => f.2.ritems) = [] := hI0
        simp [cupInOld, slLeftRead, hI0', hs0, stretchItemsOf, List.flatMap_append]
      | some p =>
        have hs1 : ∀ c, r.sbSide2b d c = [⟨2 * r.sbKeyBound, some c, p⟩] := fun c => by
          unfold Record.sbSide2b; rw [hsI]
        simp [cupInNew, slLeftRead, hs1, stretchItemsOf, List.flatMap_append]
    · rw [itemsWord_append_cc, List.length_append, hT₁, hT₂, hpos.1]
      simp only [sbItemsLen_app]; omega
    · rw [itemsWord_append_cc, List.length_append, hT₁, hT₂]
      simp only [cupInSite, Bool.false_eq_true, ↓reduceIte, sbItemsLen_app, sbItemsLen_map_relabel, List.map_append,
        eB]
      all_goals omega
    · rw [hT₁, hpos.2]
    · rw [hT₁]
      simp only [slLeftSite, ↓reduceIte, sbItemsLen_app, sbItemsLen_map_relabel, hside, eB]
      simp [sbItemsLen]
    · rw [Record.slPreRead_x r d hs]
      simp only [Record.slPreP, Record.slPreQ, List.map_append, slLeftRead, ↓reduceIte, List.append_nil]
      rw [hsideF, hsideF, hfarF, hnearF]
      have hU : ((r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hSR : ((r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hRho : ((r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hLI : ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hJI it (by
          unfold Record.sbLeftItems at hit
          obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hit
          exact List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hg'⟩))
      rw [hU, hSR, hRho, hLI]
      simp
    · intro it hit hk
      simp only [List.mem_append] at hit
      rcases hit with ((hit | hit) | hit) | hit
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp [hi₀])) hk
      · simp [hit]
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp only [List.mem_append] at hi₀ ⊢; tauto)) hk
      · simp [hit]
  · obtain ⟨eB, eA⟩ := hsT hs
    have hpos : r.slPosI r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d) ∧
        r.slPosL r' d = sbItemsLen r'.program (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d) +
          2 * sbItemsLen r'.program (r.slA d) := by
      simp [Record.slPosI, Record.slPosL, hs]
    refine Record.slPreBox_row_core_occs ops (Cat := Cat) (hN := hN) hCat hNew hK hF hWL hOW hI h hWE hJI hcovr hI' hcov' hR₂ hRpL hFC₀
      (loI := true) (loL := false) (Pre := (r.slSegU d ++ r.slBs d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (Mid := (r.slSegR d ++ r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (Post := [])
      (Q₁ := (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (Q₂ := r.sbSide2b d false ++ (r.slSegR d ++ r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        r.sbSide2b d true) (Q₃ := [])
      (AI := T₁) (BI := T₂) (AL := T₁ ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ T₂) (BL := [])
      ?_ ?_ hlT ?_ ?_ (by simp) ?_ ?_ htin hpcs hpcsL ?_ ?_
    · rw [eA]; simp [cupInOld]
    · rw [eB]
      unfold cupInNewOpt
      cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
        have hI0 : stretchItemsOf (r.sbParts d).I = [] := by
          have := length_stretchItemsOf (r.sbParts d).I
          rw [hc] at this; exact List.length_eq_zero_iff.mp this
        have hs0 : ∀ c, r.sbSide2b d c = [] := fun c => by unfold Record.sbSide2b; rw [hsI]
        have hI0' : (r.sbParts d).I.flatMap (fun f => f.2.ritems) = [] := hI0
        simp [cupInOld, slLeftRead, hI0', hs0, stretchItemsOf, List.flatMap_append]
      | some p =>
        have hs1 : ∀ c, r.sbSide2b d c = [⟨2 * r.sbKeyBound, some c, p⟩] := fun c => by
          unfold Record.sbSide2b; rw [hsI]
        simp [cupInNew, slLeftRead, hs1, stretchItemsOf, List.flatMap_append]
    · rw [hT₁, hpos.1]
    · rw [hT₁]; simp only [cupInSite, ↓reduceIte, sbItemsLen_map_relabel]
    · simp only [itemsWord_append_cc, List.length_append]
      rw [hT₁, hT₂, hdual, hfwd, hpos.2, ← eA]
      simp only [sbItemsLen_app]; omega
    · simp only [itemsWord_append_cc, List.length_append]
      rw [hT₁, hT₂, hdual, hfwd]
      simp only [slLeftSite, Bool.false_eq_true, ↓reduceIte, sbItemsLen_app, sbItemsLen_map_relabel, hside,
        List.append_nil, stretchItemsOf, List.flatMap_append, List.map_append]
      rw [show (r.sbParts d).J.flatMap (fun f => f.2.ritems) = stretchItemsOf (r.sbParts d).J from rfl,
        show (r.sbParts d).I.flatMap (fun f => f.2.ritems) = stretchItemsOf (r.sbParts d).I from rfl, ← eB, ← eA]
      simp only [sbItemsLen_app] at *; omega
    · rw [Record.slPreRead_y r d hs]
      simp only [Record.slPreP, Record.slPreQ, List.map_append, slLeftRead, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      rw [hsideF, hsideF, hfarF, hnearF]
      have hU : ((r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegU d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hSR : ((r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slSegR d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hRho : ((r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.slRho d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hMsMem it (by simp [hit]))
      have hLI : ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
          (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]; exact List.map_congr_left fun it hit => hfold it (hJI it (by
          unfold Record.sbLeftItems at hit
          obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hit
          exact List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hg'⟩))
      rw [hU, hSR, hRho, hLI]
      simp
    · intro it hit hk
      simp only [List.mem_append, List.not_mem_nil, or_false] at hit
      rcases hit with hit | ((hit | hit) | hit)
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp [hi₀])) hk
      · simp [hit]
      · exfalso
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hit
        exact hnot i₀ (hMsMem i₀ (by simp only [List.mem_append] at hi₀ ⊢; tauto)) hk
      · simp [hit]

/-- **The old occurrences along the row up to the record before the box** (the statement `SLPreBoxOccs`). -/
theorem slPreBoxOccs_holds : SLPreBoxOccs D Cat K Kt letters decs PM ops test scale := by
  intro hCat hNew hK htr hF hWL hOW x r r' d hH hA _ hPG hFCG hop hH' hcov' n hn
  obtain ⟨-, -, -, hO, -⟩ := slPreBox_row_holds_occs D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL
    hOW x r r' d hH hA hPG hFCG hop hH' hcov' hn
  exact hO

end Holds

end SymPlGH.Paper.Section14Record
