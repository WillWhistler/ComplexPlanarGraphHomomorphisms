module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxI
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLEnd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsHead

/-!
# The runs of the shaded doubled leaf: the sides of the new crossings exchanged (Lemma
14.39(d))

The cups of the row write the new crossings with the passage, their far sides in the old places of the moved items;
the record before the box has them with the inverse passage and the sides exchanged. The record before the box with the
sides of the new keys exchanged (`Record.slPreFlip`) gives it back by exchanging them again (`Record.slPreFlip_flip`),
which keeps the runs of the diagram (`Record.FlipItems.runLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r R : Record) (d : ℕ)

/-- **The record before the box with the sides of the new keys exchanged**: the new crossings with the passage. -/
def slPreFlip : Record :=
  { r.slPreBox ops R d with
    vertexTrees := r.sbRrTrees d ++ (r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
    faces := (r.slPreBox ops R d).faces.map (flipFace (r.sbNewKeys d)) }

end Record

section Flip

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r R : Record} {d : ℕ}

/-- **Exchanging the sides of the new keys back gives the record before the box**, provided the keys of the old trees
lie below `2b` and the trees of the left side take keys only among the new ones. -/
theorem Record.slPreFlip_flip
    (hX : ∀ x ∈ (r.sbRrTrees d).map Prod.snd |>.flatMap RTree.crossingsKI, x.1 < 2 * r.sbKeyBound)
    (hZ : ∀ x ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI, x.1 < 2 * r.sbKeyBound)
    (hT : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d) :
    Record.FlipItems (r.sbNewKeys d) (r.slPreFlip ops R d) (r.slPreBox ops R d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := crossCup_kn (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1
  have htrF : (r.slPreFlip ops R d).trees = (r.sbRrTrees d).map Prod.snd ++
      ((r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map Prod.snd) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd) := by
    rw [Record.trees_split]; simp [Record.slPreFlip, Record.slPreBox, Record.slRrE, Record.slRr, Record.slR, Record.stretchTrees, List.map_append]
  have htrM : (r.slPreBox ops R d).trees = (r.sbRrTrees d).map Prod.snd ++
      ((r.sbNewCross d).map Prod.snd) ++ (r.stretches.flatMap fun s => s.2.map Prod.snd) := by
    rw [Record.trees_split]; simp [Record.slPreBox, Record.slRrE, Record.slRr, Record.slR, Record.stretchTrees, List.map_append]
  have hside : ∀ (g : RTree → List (ℕ × ℕ)), (∀ key p inv, g (.crossing key p inv (.equality .nil)) =
      g (.crossing key p true (.equality .nil))) →
      ((r.sbSideCross d).map Prod.snd).flatMap g =
        ((match (r.sbParts d).sI.1 with
          | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil))]
          | none => []).map Prod.snd).flatMap g := by
    intro g hg
    unfold Record.sbSideCross
    cases (r.sbParts d).sI.1 with
    | none => rfl
    | some p => simp [hg]
  refine ⟨rfl, rfl, rfl, ?_, fun x => ?_, fun x => ?_, fun κ => ?_⟩
  · show (r.slPreBox ops R d).faces = ((r.slPreBox ops R d).faces.map (Record.flipFace (r.sbNewKeys d))).map _
    rw [List.map_map]
    conv_lhs => rw [← List.map_id (r.slPreBox ops R d).faces]
    refine List.map_congr_left fun f _ => ?_
    simp [Record.flipFace, List.map_map, Function.comp_def, flipItem_flipItem]
  · unfold Record.crossingItems
    rw [htrF, htrM]
    simp only [List.flatMap_append, List.map_append]
    rw [hside RTree.crossingsKN (fun _ _ _ => rfl), h1]
    unfold Record.sbNewCross
    simp only [List.map_append, List.flatMap_append, List.append_assoc]
    exact Iff.rfl
  · unfold Record.readoutItems
    rw [htrF, htrM]
    simp only [List.flatMap_append, List.map_append]
    unfold Record.sbNewCross Record.sbSideCross
    cases (r.sbParts d).sI.1 <;>
      simp [List.flatMap_append, h2, h3, RTree.readoutsKND, RForest.readoutsKND]
  · have hS2 : ∀ κ' ∈ r.sbNewKeys d, 2 * r.sbKeyBound ≤ κ' := by
      intro κ' hκ'
      simp only [Record.sbNewKeys, Record.sbLeftKeys, List.mem_cons, List.mem_map, List.mem_range] at hκ'
      rcases hκ' with rfl | ⟨i, -, rfl⟩ <;> omega
    set X := ((r.sbRrTrees d).map Prod.snd).flatMap RTree.crossingsKI with hXd
    set Z := (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI with hZd
    set MF := ((r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map Prod.snd).flatMap
      RTree.crossingsKI with hMF
    have hMM : ((r.sbNewCross d).map Prod.snd).flatMap RTree.crossingsKI = MF.map fun x => (x.1, !x.2) := by
      rw [hMF]
      unfold Record.sbNewCross Record.sbSideCross
      cases (r.sbParts d).sI.1 <;>
        simp [List.flatMap_append, h4, RTree.crossingsKI, RForest.crossingsKI]
    have hiF : Record.crossingInvs (r.slPreFlip ops R d) = X ++ (MF ++ Z) := by
      unfold Record.crossingInvs; rw [htrF]; simp only [List.flatMap_append, List.append_assoc]; rfl
    have hiM : Record.crossingInvs (r.slPreBox ops R d) = X ++ ((MF.map fun x => (x.1, !x.2)) ++ Z) := by
      unfold Record.crossingInvs; rw [htrM]; simp only [List.flatMap_append, List.append_assoc, hMM]; rfl
    have hMFk : ∀ x ∈ MF, x.1 ∈ r.sbNewKeys d := by
      intro x hx
      rw [hMF, List.map_append, List.flatMap_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · unfold Record.sbSideCross at hx
        cases hs : (r.sbParts d).sI.1 with
        | none => rw [hs] at hx; simp at hx
        | some p =>
          rw [hs] at hx
          simp [RTree.crossingsKI, RForest.crossingsKI] at hx
          rw [hx]; simp [Record.sbNewKeys]
      · have := hT _ (h5 (List.mem_map_of_mem hx))
        simp [Record.sbNewKeys, this]
    have none_of : ∀ (A : List (ℕ × Bool)), (∀ x ∈ A, x.1 < 2 * r.sbKeyBound) → 2 * r.sbKeyBound ≤ κ →
        A.lookup κ = none := fun A hA hκ => lookup_none_of_not_mem_fst A (fun hm => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; have := hA x hx; omega)
    rw [hiF, hiM, lookup_append_or, lookup_append_or, lookup_append_or, lookup_append_or, lookup_map_not]
    by_cases hκ : κ ∈ r.sbNewKeys d
    · have hκ2 := hS2 κ hκ
      rw [none_of X hX hκ2, none_of Z hZ hκ2]
      cases MF.lookup κ <;> simp [hκ]
    · have hn : MF.lookup κ = none := lookup_none_of_not_mem_fst MF (fun hm => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; exact hκ (hMFk x hx))
      rw [hn]
      cases X.lookup κ <;> cases Z.lookup κ <;> simp [hκ]

end Flip

section Finish

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r R : Record} {d : ℕ}

/-- **From the record after the cups of the trees of the left side to the record before the box**: a record with the
same diagram as the record with the sides of the new keys exchanged, then the exchange; the record before the box has
the facts of the row. -/
theorem Record.slPreBox_finish (hI : RunInv K r) (h : SLShape r d)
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
  exact ⟨_, hch, rfl, hFl.wrapFacts FpF hS⟩

end Finish

end SymPlGH.Paper.Section14Record
