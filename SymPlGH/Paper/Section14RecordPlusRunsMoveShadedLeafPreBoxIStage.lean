module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRot

/-!
# The runs of the shaded doubled leaf: the record after the cup of `I` (Lemma
14.39(d))

From the record after the two rotations, the cup of the string of `I` with the crossing `2b` (nothing when the string
of `I` is empty) keeps the runs of the diagram and leads to a record with the facts of the row, the crossing `2b` as a
tree of its own, the face `W` holding the content with the cup of `I` (`Record.slIStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r Rc : Record} {d : ℕ}

/-- A reading of known words cut where the target items are cut. -/
theorem words_cut {ws : WordProgram} {w : RItem → Word} {T₁ T₂ : List Item} {X Y : List RItem}
    (h : itemsWord ws (T₁ ++ T₂) = (X ++ Y).flatMap w) (hl : (itemsWord ws T₁).length = (X.flatMap w).length) :
    itemsWord ws T₁ = X.flatMap w ∧ itemsWord ws T₂ = Y.flatMap w := by
  rw [itemsWord_append_cc, List.flatMap_append] at h
  exact List.append_inj h hl

theorem slLeftRead_split (lo : Bool) (Q₁ Q₂ Q₃ A₁ B₁ N₂ T : List RItem) :
    slLeftRead lo Q₁ Q₂ Q₃ A₁ B₁ N₂ T = slLeftSite lo Q₁ Q₂ A₁ N₂ T ++ slLeftRest lo Q₂ Q₃ B₁ N₂ T := by
  cases lo <;> simp [slLeftRead, slLeftSite, slLeftRest]

/-- The reading after the cup of `I`, or the reading before it when the string of `I` is empty. -/
def cupInNewOpt (o : Option ℕ) (lo : Bool) (Pre Mid Mv Post : List RItem) (K₀ : ℕ) : List RItem :=
  match o with
  | some p => cupInNew lo Pre Mid Mv Post K₀ p
  | none => cupInOld lo Pre Mid Mv Post

theorem slFlatMap_itemWord_length (s : Record) (l : List RItem) :
    (l.flatMap s.itemWord).length = sbItemsLen s.program l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, itemWord_length_rs, sbItemsLen]

section IStage

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record after the cup of `I`.** -/
theorem Record.slIStage (hI : RunInv K r) (h : SLShape r d)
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
    (hno : Record.NoOcc Cat K s₂ r.program.length (r.sbParts d).sL.2.length) :
    ∃ (rs : List Record) (s₃ : Record), List.IsChain (Record.RunLink Cat K) (s₂ :: rs) ∧ rs.getLastD s₂ = s₃ ∧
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
    refine ⟨[], s₂, .singleton _, rfl, F₂, by rw [hshape], by rw [hv, hside, List.append_nil], hflen, ?_, ?_, ?_,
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
    refine ⟨[s₃], s₃, .cons_cons hL (.singleton _), rfl, F₃, ?_, ?_, ?_, ?_, ?_, hXc, hno₃, fun x => ?_, ?_,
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

section Init

/-- **The record before the cups of the trees of the left side.** -/
theorem Record.slLeft_init (hI : RunInv K r) (h : SLShape r d)
    (hRp : ∃ more, Rc.program = (r.sbParts d).sL.2 ++ more)
    {s₂ s₃ : Record} (hshape₂ : s₂ = { r.slRrE Rc d with faces := s₂.faces })
    (hoth₂ : ∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) →
      s₂.faces.getD f ([], [], 0) = (r.slRrE Rc d).faces.getD f ([], [], 0))
    (hdarts₂ : (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 =
      (r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1)
    (F₃ : Record.WrapFacts Cat K s₃)
    (hsh : s₃ = { r.slRrE Rc d with vertexTrees := s₃.vertexTrees, faces := s₃.faces })
    (hvt : s₃.vertexTrees = r.sbRrTrees d ++ r.sbSideCross d) (hfl : s₃.faces.length = r.faces.length)
    {loL : Bool} {Q₁ Q₂ Q₃ : List RItem}
    (hrd : Record.faceReading (s₃.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      slLeftRead loL Q₁ Q₂ Q₃ [] [] [] ((stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d))))
    {c₁ n₁ : ℕ} (hcon : Record.faceContent s₃ (Section14Record.faceOf r (r.graph.L d)) = c₁)
    {AL BL : List Item} {x₁ : CExpr P.R.signature} (hx₁ : Record.ExpAt Cat K Rc c₁ x₁ (AL ++ BL))
    (hlenAL : (itemsWord Rc.program AL).length = sbItemsLen Rc.program
      (slLeftSite loL Q₁ Q₂ [] [] ((stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d)))))
    (htl : ∀ it ∈ AL ++ BL, it.InProgram (r.sbParts d).sI.2)
    (hno : Record.NoOcc Cat K s₃ (r.sbParts d).sI.2.length (r.sbParts d).sL.2.length)
    (hcr : ∀ x, x ∈ Record.crossingItems s₃ ↔ x ∈ Record.crossingItems s₂ ∨
      ∃ p, (r.sbParts d).sI.1 = some p ∧ x = (2 * r.sbKeyBound, p))
    (hrdI : Record.readoutItems s₃ = Record.readoutItems s₂)
    (hsd : ∀ κ < 2 * r.sbKeyBound, ∀ c, Record.sideDual s₃ κ c = Record.sideDual s₂ κ c)
    (hiw : ∀ it : RItem, it.key < 2 * r.sbKeyBound → s₃.itemWord it = s₂.itemWord it)
    (hkeys : ∀ it ∈ s₃.allItems, it.key < 2 * r.sbKeyBound + 1)
    (hoth : ∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) → s₃.faces.getD f ([], [], 0) = s₂.faces.getD f ([], [], 0))
    (hdarts : (s₃.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 =
      (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1)
    (hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    Record.SlLeftState Cat K r Rc d loL Q₁ Q₂ Q₃ AL BL x₁ n₁ c₁ s₃ (r.sbJI d) (r.sbParts d).sI.2 0 [] [] [] []
      (r.sbSideCross d) := by
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  have hp₃ : s₃.program = Rc.program := by rw [hsh]; rfl
  have he₃ : s₃.exprs = Rc.exprs := by rw [hsh]; rfl
  have hp₂ : s₂.program = Rc.program := by rw [hshape₂]; rfl
  obtain ⟨tk₁, tk₂, tkey, tcN, trN, tcr, trd, tsd, tiw⟩ := Record.slRr_treeFacts hI h Rc (s := s₂) hp₂
    (by rw [hshape₂]; rfl) (by rw [hshape₂]; rfl)
  obtain ⟨⟨mr, hmr⟩, hBI, hPI⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
  obtain ⟨mRc, hmRc⟩ := hRp
  have hfa : iW < s₃.faces.length := by rw [hfl]; exact hWlt
  have hAin : ∀ it ∈ AL, it.InProgram s₃.program := by
    intro it hit
    have := htl it (List.mem_append_left _ hit)
    cases it with
    | node i b =>
      show i < s₃.program.length
      have hi : i < (r.sbParts d).sI.2.length := this
      rw [hp₃, hmRc, hmI]; simp; omega
    | wire a => trivial
  obtain ⟨t, ht, hw⟩ := F₃.words iW hfa
  rw [hcon, exprLegs_congr hp₃ he₃, hx₁.2] at ht
  cases ht
  rw [hrd, slLeftRead_split] at hw
  obtain ⟨hwA, hwB⟩ := words_cut hw (by rw [slFlatMap_itemWord_length, hp₃]; exact hlenAL)
  refine
    { wf := F₃
      shape := hsh
      vtrees := hvt
      flen := hfl
      ext := ⟨mRc, by rw [hp₃, hmRc]; rfl⟩
      endProg := rfl
      wsExt := ⟨[], by simp⟩
      wsB := hBI
      noOcc := hno
      rd := hrd
      node := by rw [hcon]; rfl
      exp := by rw [hcon]; simpa [PlusCatalogue.cupDatas, PlusCatalogue.chainE, fwdItems, dualRevItems] using hx₁
      slots := ?_
      wordsA := by simpa [fwdItems] using hwA
      wordsB := by simpa [dualRevItems] using hwB
      prevLt := fun q hq => by simp at hq
      tlIn := htl
      pieces := rfl
      keysI := fun it hit => by have := hkeys it hit; omega
      keysC := fun x hx => by
        rcases (hcr x).mp hx with h' | ⟨p, -, rfl⟩
        · have := tk₁ x h'; omega
        · simp only; omega
      keysR := fun x hx => by rw [hrdI] at hx; exact tk₂ x hx
      key := fun {κ q q'} h₁ h₂ => by
        have back : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems s₃ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₃) →
            (∃ p, (r.sbParts d).sI.1 = some p ∧ κ = 2 * r.sbKeyBound ∧ q = p) ∨
              ((κ, q) ∈ Record.crossingItems s₂ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₂) := by
          intro q hq
          rcases hq with hq | ⟨e, hq⟩
          · rcases (hcr _).mp hq with hq' | ⟨p, hp, e'⟩
            · exact .inr (.inl hq')
            · simp only [Prod.mk.injEq] at e'; exact .inl ⟨p, hp, e'⟩
          · rw [hrdI] at hq; exact .inr (.inr ⟨e, hq⟩)
        rcases back h₁ with ⟨p₁, hp₁, e₁, rfl⟩ | h₁' <;> rcases back h₂ with ⟨p₂, hp₂, e₂, rfl⟩ | h₂'
        · rw [hp₁] at hp₂; cases hp₂; rfl
        · exfalso; subst e₁
          rcases h₂' with h₂' | ⟨e, h₂'⟩
          · have := tk₁ _ h₂'; simp only at this; omega
          · have := tk₂ _ h₂'; simp only at this; omega
        · exfalso; subst e₂
          rcases h₁' with h₁' | ⟨e, h₁'⟩
          · have := tk₁ _ h₁'; simp only at this; omega
          · have := tk₂ _ h₁'; simp only at this; omega
        · exact tkey h₁' h₂'
      crN := fun x hx => by
        rcases (hcr x).mp hx with h' | ⟨p, hp, rfl⟩
        · have := tcN x h'; rw [hmr, List.length_append]; omega
        · exact hPI p hp
      rdN := fun x hx => by rw [hrdI] at hx; exact trN x hx
      crossOld := fun x hx => (hcr x).mpr (.inl (by rw [tcr]; exact hx))
      readEq := by rw [hrdI, trd]
      sdOld := fun κ hκ c => by rw [hsd κ hκ c, tsd]
      iwOld := fun it hit => by rw [hiw it hit, tiw]
      fsSub := fun _ hg => hg
      others := fun f hf => by rw [hoth f hf, hoth₂ f hf]
      darts := by rw [hdarts, hdarts₂] }
  have e : AL ++ fwdItems ([] : List ℕ) = AL := by simp [fwdItems]
  rw [e, pLen_ports_flatW _ hAin, hwA, length_flatW_flatMap_itemWord]; rfl

end Init

end SymPlGH.Paper.Section14Record
