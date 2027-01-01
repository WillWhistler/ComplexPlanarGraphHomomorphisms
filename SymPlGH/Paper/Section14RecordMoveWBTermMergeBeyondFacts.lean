module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeBeyondState
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeRoot

/-!
# The unshaded bigon on records: the record readings of the face beyond (Theorem 14.10)

For a record describing an unmarked state, at the dart `d` of the bigon: the face beyond reads `U S V` before the
merge and `U ρ V` after it, with `ρ` the near side of the root crossing; the entries away from the dart of the deleted
`P` keep their legs, and the entry of `P` reads, after the fringe legs of its edge, the far side of `P` before the merge
and the near side of `ρ` after it, followed by the same legs (`merge_beyond_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem readingLegs_append_mg (ws : WordProgram) (nm : Naming) (l l' : List RItem) :
    readingLegs ws nm (l ++ l') = readingLegs ws nm l ++ readingLegs ws nm l' := by
  simp [readingLegs]

/-- Items whose nodes are written read the same legs on a longer program. -/
theorem readingLegs_extend (ws more : WordProgram) (nm : Naming) {l : List RItem} (h : ∀ it ∈ l, it.node < ws.length) :
    readingLegs (ws ++ more) nm l = readingLegs ws nm l := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  simp only [RItem.legs, WordProgram.word_append _ _ (h it hit)]

section Facts

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)

include hD hu hS in
/-- **The record readings of the face beyond.** -/
theorem merge_beyond_facts (d : Dt) (vis : Bool) (hkb : st.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true)
    (hsh : MergeContentShape r (e d).val vis) {a Sg : List ℕ}
    (hSl : readingLegs r.program nm (r.mgS (e d).val vis) = Sg)
    (hρl : readingLegs r.program nm (rootItems (r.mgRoot (e d).val vis)) = a)
    (hρn : ∀ it ∈ rootItems (r.mgRoot (e d).val vis), it.node < r.program.length)
    {ws' : WordProgram} {more : WordProgram} (hws : ws' = r.program ++ more) (c : ℕ) :
    readingLegs r.program nm (Record.faceReading (r.mgFB (e d).val)) =
        readingLegs r.program nm (r.mgU (e d).val) ++ Sg ++ readingLegs r.program nm (r.mgV (e d).val vis) ∧
      readingLegs ws' nm (Record.faceReading
        ((r.mgFB (e d).val).1.map (rankBelow (ubKeep r.graph (e d).val)),
          (r.mgFB (e d).val).2.1.modify ((r.mgFB (e d).val).1.idxOf (r.graph.mgKz (e d).val))
            (mergeEntry (r.mgN₀ (e d).val) (r.mgRoot (e d).val vis) (r.mgHasP (e d).val vis)), c)) =
        readingLegs r.program nm (r.mgU (e d).val) ++ a ++ readingLegs r.program nm (r.mgV (e d).val vis) ∧
      (∀ (k : ℕ) (hk : k < (r.mgFB (e d).val).2.1.length),
        readingLegs ws' nm (r.mgFB (e d).val).2.1[k] = readingLegs r.program nm (r.mgFB (e d).val).2.1[k]) ∧
      ∀ (hk : (r.mgFB (e d).val).1.idxOf (r.graph.mgKz (e d).val) < (r.mgFB (e d).val).2.1.length), ∃ Rest,
        readingLegs r.program nm
            (r.mgFB (e d).val).2.1[(r.mgFB (e d).val).1.idxOf (r.graph.mgKz (e d).val)] =
          st.deco.fringeLegs (st.S.right (st.S.left⁻¹ (st.S.left⁻¹ d))) ++ Sg ++ Rest ∧
        readingLegs ws' nm (mergeEntry (r.mgN₀ (e d).val) (r.mgRoot (e d).val vis) (r.mgHasP (e d).val vis)
            (r.mgFB (e d).val).2.1[(r.mgFB (e d).val).1.idxOf (r.graph.mgKz (e d).val)]) =
          st.deco.fringeLegs (st.S.right (st.S.left⁻¹ (st.S.left⁻¹ d))) ++ a ++ Rest := by
  set i := (e d).val with hi
  set kz := st.S.left⁻¹ (st.S.left⁻¹ d) with hkzdef
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hkz : r.graph.mgKz i = (e kz).val := by
    show r.graph.Linv (r.graph.Linv (e d).val) = _
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]
  have hnd := hS.facesNodup.1
  have hfB : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB
    rw [List.getD_eq_getElem _ _ hsh.fB_lt]
    exact List.getElem_mem _
  obtain ⟨hBnd, hBlt, hBlen⟩ := face_facts hS hfB
  have hJ : r.mgJ i < (r.mgFB i).2.1.length := by
    rw [hBlen]; exact List.idxOf_lt_length_iff.mpr hsh.kz_mem
  have hitems : ∀ it ∈ Record.faceReading (r.mgFB i), it.node < r.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hfB hit)
  have hentries : ∀ k (hk : k < (r.mgFB i).2.1.length), ∀ it ∈ (r.mgFB i).2.1[k], it.node < r.program.length :=
    fun k hk it hit => hitems it (by
      unfold Record.faceReading
      exact List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr (List.getElem_mem hk), hit⟩)
  have hread := Record.reading_mgFB r i vis hJ
  refine ⟨?_, ?_, fun k hk => by rw [hws]; exact readingLegs_extend _ _ _ (hentries k hk), ?_⟩
  · rw [hread, readingLegs_append_mg, readingLegs_append_mg, hSl]
  · have hnew := Record.reading_mgFaceB_new r i vis c hJ
    have e₁ : Record.faceReading
        ((r.mgFB i).1.map (rankBelow (ubKeep r.graph i)),
          (r.mgFB i).2.1.modify ((r.mgFB i).1.idxOf (r.graph.mgKz i))
            (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis)), c) =
        Record.faceReading (r.mgFaceB i (r.mgRoot i vis) ((r.mgFB i).1, (r.mgFB i).2.1, c)) := rfl
    have hnU : ∀ it ∈ r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis, it.node < r.program.length := by
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (h | h) | h
      · exact hitems it (by rw [hread]; simp [h])
      · exact hρn it h
      · exact hitems it (by rw [hread]; simp [h])
    rw [e₁, hnew, hws, readingLegs_extend _ _ _ hnU, readingLegs_append_mg, readingLegs_append_mg, hρl]
  · intro hk
    set J := (r.mgFB i).1.idxOf (r.graph.mgKz i) with hJdef
    have hXJ : (r.mgFB i).2.1[J] = r.mgEntry i := by
      show (r.mgFB i).2.1[J] = (r.mgFB i).2.1.getD J []
      rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨t, ht⟩ := stretch_prefix hS hfB hsh.kz_mem
    have ht' : r.stretchItems (r.graph.R (r.graph.mgKz i)) ++ t = r.mgEntry i := ht
    have hfit : ∀ g ∈ r.stretchOf (e (st.S.right kz)).val, g.2.ReadoutsFit r.program := fun g hg =>
      hS.fit _ (stretchOf_trees _ g hg)
    have hRs : readingLegs r.program nm (r.stretchItems (r.graph.R (r.graph.mgKz i))) =
        st.deco.fringeLegs (st.S.right kz) := by
      rw [hkz, spot_R hD]
      show readingLegs r.program nm (intervalItems (r.stretchOf (e (st.S.right kz)).val)) = _
      rw [readingLegs_intervalItems r.program nm _ hfit]
      exact (fringeLegs_of_matches r.program nm (hD.2.1.2.2.2.2.2.2.1 (st.S.right kz))).symm
    set k' := if r.mgHasP i vis then 1 else 0 with hk'
    have hdrop : (r.mgEntry i).drop (r.mgN₀ i) = t := by
      rw [← ht']; exact List.drop_left
    have hSeq : r.mgS i vis = t.take k' := by
      show ((r.mgEntry i).drop (r.mgN₀ i)).take k' = _
      rw [hdrop]
    have hmem : ∀ it ∈ r.mgEntry i, it.node < r.program.length := fun it hit =>
      hentries J hk it (by rw [hXJ]; exact hit)
    refine ⟨readingLegs r.program nm (t.drop k'), ?_, ?_⟩
    · have hsplit : readingLegs r.program nm t = Sg ++ readingLegs r.program nm (t.drop k') := by
        conv_lhs => rw [← List.take_append_drop k' t]
        rw [readingLegs_append_mg, ← hSeq, hSl]
      rw [hXJ, ← ht', readingLegs_append_mg, hRs, hsplit, List.append_assoc]
    · rw [hXJ]
      have hme : mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis) (r.mgEntry i) =
          r.stretchItems (r.graph.R (r.graph.mgKz i)) ++ rootItems (r.mgRoot i vis) ++ t.drop k' := by
        unfold mergeEntry
        rw [hdrop]
        congr 2
        rw [← ht']; exact List.take_left
      have hn : ∀ it ∈ mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis) (r.mgEntry i),
          it.node < r.program.length := by
        intro it hit
        rw [hme] at hit
        simp only [List.mem_append] at hit
        rcases hit with (h | h) | h
        · exact hmem it (by rw [← ht']; exact List.mem_append_left _ h)
        · exact hρn it h
        · exact hmem it (by rw [← ht']; exact List.mem_append_right _ (List.mem_of_mem_drop h))
      rw [hws, readingLegs_extend _ _ _ hn, hme, readingLegs_append_mg, readingLegs_append_mg, hRs, hρl,
        List.append_assoc]

include hD hu hS in
/-- **The legs of `S` and of the near side of the root crossing**: `S` reads the far side of the crossing of the
deleted `P` (nothing when `P` is bare), and the near side of the root crossing reads the first side of the root
strip. -/
theorem merge_side_legs (d : Dt) (vis : Bool) (hsh : MergeContentShape r (e d).val vis)
    {W : Word} {a b Sg : List ℕ} (hshape : MergeShape r nm (e d).val (r.mgRoot (e d).val vis) W a b)
    (hroot : MergeRootOK r.program nm (r.mgRoot (e d).val vis) W a b)
    (hX : ∃ w ∈ r.vertexTrees, w.1 = (e d).val)
    (hchain : ∀ w ∈ r.vertexTrees, w.1 = (e d).val → ∀ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot (r.mgRoot (e d).val vis) body → (body = .equality (.cons Ar rest) ∨ body = Ar) →
      Ar.chainTo (r.mgKzN (e d).val) = true →
      (∃ κ p inv, Ar = .crossing κ p inv (.corner (r.mgKzN (e d).val)) ∧
        Sg = names nm κ farSide 0 (crossWord r.program p inv).length) ∨
      (Ar = .corner (r.mgKzN (e d).val) ∧ Sg = [])) :
    readingLegs r.program nm (r.mgS (e d).val vis) = Sg ∧
      readingLegs r.program nm (rootItems (r.mgRoot (e d).val vis)) = a ∧
      ∀ it ∈ rootItems (r.mgRoot (e d).val vis), it.node < r.program.length := by
  set i := (e d).val with hi
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  obtain ⟨w₀, hf₀⟩ : ∃ w₀, r.vertexTrees.find? (fun v => decide (v.1 = i)) = some w₀ := by
    obtain ⟨w, hw, h1⟩ := hX
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w, hw, by simp [h1]⟩)
  have hw₀ : w₀ ∈ r.vertexTrees := List.mem_of_find?_eq_some hf₀
  have hw₀1 : w₀.1 = i := by simpa using List.find?_some hf₀
  have hTX : r.mgTreeX i = w₀.2 := by unfold Record.mgTreeX; rw [hf₀]; rfl
  have hw₀r : w₀.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw₀)
  have hw₀t : w₀.2 ∈ r.trees := List.mem_append_left _ (List.mem_map_of_mem hw₀)
  obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w₀ hw₀ hw₀1
  have hfB : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB
    rw [List.getD_eq_getElem _ _ hsh.fB_lt]
    exact List.getElem_mem _
  have hSmem : ∀ it ∈ r.mgS i vis, it ∈ r.treeItems := fun it hit => by
    refine hS.itemsOfTrees it (List.mem_flatMap.mpr ⟨r.mgFB i, hfB, ?_⟩)
    have h₁ : it ∈ r.mgEntry i := List.mem_of_mem_drop (List.mem_of_mem_take hit)
    unfold Record.mgEntry at h₁
    by_cases hJ : r.mgJ i < (r.mgFB i).2.1.length
    · rw [List.getD_eq_getElem _ _ hJ] at h₁
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hJ, h₁⟩
    · rw [List.getD_eq_default _ _ (by omega)] at h₁
      exact absurd h₁ List.not_mem_nil
  refine ⟨?_, ?_, ?_⟩
  · rcases hchain w₀ hw₀ hw₀1 body Ar rest hw2 hbody hAr with ⟨κ, p, inv, hArE, hSg⟩ | ⟨hArE, hSg⟩
    · have hPK : r.mgPKey i vis = some κ := by
        unfold Record.mgPKey
        rw [hTX, hw2, pKey_wrapRoot]
        exact (bodyChainKey_chain hbody).1 κ p inv hArE
      have hHas : r.mgHasP i vis = true := by unfold Record.mgHasP; rw [hPK]; rfl
      have hne : r.mgS i vis ≠ [] := fun h => by rw [hsh.s_iff.mp h] at hHas; exact absurd hHas (by decide)
      have hle : (r.mgS i vis).length ≤ 1 := by
        unfold Record.mgS; rw [hHas]; simp
      obtain ⟨it, hit⟩ : ∃ it, r.mgS i vis = [it] := by
        match h : r.mgS i vis, hne, hle with
        | [it], _, _ => exact ⟨it, rfl⟩
      obtain ⟨κ', p', hPK', rfl, -⟩ := hsh.far it hit
      rw [hPK] at hPK'
      obtain rfl := Option.some.inj hPK'
      have hfT : (⟨κ, some true, p⟩ : RItem) ∈ r.treeItems := by
        refine List.mem_flatMap.mpr ⟨w₀.2, hw₀r, ?_⟩
        rw [hw2]
        cases r.mgRoot i vis <;>
          rcases hbody with rfl | rfl <;> simp [wrapRoot, RTree.ritems, RForest.ritems, hArE]
      have hgT : (⟨κ, some true, p'⟩ : RItem) ∈ r.treeItems := hSmem _ (by rw [hit]; exact List.mem_singleton_self _)
      have hpe : (⟨κ, some true, p'⟩ : RItem) = ⟨κ, some true, p⟩ :=
        eq_of_head_legs r.program nm hTnd hTL hgT hfT (head_legs_ne _ _ _ (hTw _ hgT).2)
          (head_legs_ne _ _ _ (hTw _ hfT).2)
      rw [hit, hpe, hSg]
      simp [readingLegs, RItem.legs, RItem.sideCode, length_crossWord]
    · have hPK : r.mgPKey i vis = none := by
        unfold Record.mgPKey
        rw [hTX, hw2, pKey_wrapRoot]
        exact (bodyChainKey_chain hbody).2 hArE
      have hHas : r.mgHasP i vis = false := by unfold Record.mgHasP; rw [hPK]; rfl
      have hS0 : r.mgS i vis = [] := by unfold Record.mgS; rw [hHas]; simp
      rw [hS0, hSg]; rfl
  · revert hroot
    cases r.mgRoot i vis with
    | none => intro hroot; obtain ⟨-, rfl, -⟩ := hroot; rfl
    | some x =>
      intro hroot
      obtain ⟨hW, ha, -, -⟩ := hroot
      rw [← ha, ← hW]
      simp [rootItems, readingLegs, RItem.legs, RItem.sideCode, length_crossWord]
  · intro it hit
    rcases hρ : r.mgRoot i vis with _ | x
    · rw [hρ] at hit; simp [rootItems] at hit
    · rw [hρ] at hit hw2
      simp only [rootItems, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hit
      subst hit
      have hm : (⟨x.1, some false, x.2.1⟩ : RItem) ∈ w₀.2.ritems := by rw [hw2]; simp [wrapRoot, RTree.ritems]
      exact (RTree.mem_ritems w₀.2 (hS.treesBelow w₀.2 hw₀t) _ hm).2

end Facts

end SymPlGH.Paper.Section14Record
