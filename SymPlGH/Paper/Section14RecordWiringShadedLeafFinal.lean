module

public import SymPlGH.Paper.Section14RecordWiringSeriesKindsBox
public import SymPlGH.Paper.Section14RecordWiringShadedLeafFinalMerges
public import SymPlGH.Paper.Section14RecordWiringShadedLeafSeries
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubTreeBoxed

/-!
# The occurrences of the old nodes in the final digon of the shaded doubled leaf (Lemma 14.39 (d), proof of
Lemma 14.23)

In the final digon the record after the move is reached from the record before the box through the box of the closed
tree of the leaf, the first retirement (`Record.slFinal_firstMerge_oldOccs`), the closed tree of the hub made one tree
(a re-rooting), put into its box (`slHubTreeBoxed_oldOccs`, a transfer of runs whose old nodes are those below the
cutoff and the letters), its fresh crossings re-noded (`slHubRenode_oldOccs`, a renaming of the letters), and the last
retirement (`SLHubFacts.lastMerge_oldOccs`). Along each the old nodes, those below the program of the record before the
move, occur only where they occurred; so they do from the record before the box to the record after the move
(`slBoxFinalOccs_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Pieces

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option maxHeartbeats 2000000 in
/-- **The re-noding of the fresh crossings of the hub: the old nodes occur only where they occurred**, the nodes below
`nb` taken as old, `nb` at most the length of the program of the content with the closed tree of the leaf retired. -/
theorem Record.slHubBoxed_renode_oldOccs (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record)
    (d N N' : ℕ) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (h2 : r.vertexTrees.length = 2) (hix : (r.sbParts d).ix < r.vertexTrees.length)
    (hiy : (r.sbParts d).iy < r.vertexTrees.length) (hne : (r.sbParts d).ix ≠ (r.sbParts d).iy)
    (hst : ∀ s ∈ r.stretches, s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d)
    (hZ : r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d = (r.slTh₀ d).ritems) (hk : (r.slTh₀ d).keys.Nodup)
    (hkT : ((r.slHubRec ops scale r' d N).trees.flatMap RTree.keys).Nodup)
    (hc₀ : ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slBoxH ops scale d N N').1.program.length)
    (hSext : (r.slBoxH ops scale d N N').1.Extends r')
    (hNVext : ∃ more, r'.program = (r.slNVH ops scale d N N').2 ++ more)
    (hWG : WlpGood (r.slBoxH ops scale d N N').1)
    (hn₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    (hR3 : (r.slRf₃ ops scale d N).1.Extends (r.slBoxH ops scale d N N').1)
    (hnD : (r.slBoxH ops scale d N N').2.node < (r.slBoxH ops scale d N N').1.exprs.length)
    (hB : Backward r'.program) (hEB : r'.ExprsBackward) (hcov : r'.Covered Cat K)
    {nb : ℕ} (hnb : nb ≤ (r.slRf₃ ops scale d N).1.program.length) :
    Record.OldOccs Cat K nb (r.slHubBoxed ops scale r' d N N') (r.slHubDone ops scale r' d N N') := by
  set T := r.slHubBoxed ops scale r' d N N' with hT
  set es := r.slHubEs ops scale r' d N N' with hes
  set n := (r.slTh₀ d).ritems.length with hn
  set n₀ := (r.slBoxH ops scale d N N').1.program.length with hn₀
  set NV := r.slNVH ops scale d N N' with hNV
  have hNVd : NV = slRegroupNodes (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour := rfl
  have hTp : T.program = r'.program := rfl
  have hTe : T.exprs = r'.exprs := rfl
  -- the contour lists the sides the items read
  have hth : r.slTh₀ d ∈ (r.slHubRec ops scale r' d N).trees := by
    show r.slTh₀ d ∈ (((r.sbRrTrees d).set _ _).set _ _).map Prod.snd ++ _
    refine List.mem_append_left _ (List.mem_map.mpr ⟨((r.sbParts d).vx.1.1, r.slTh₀ d), ?_, rfl⟩)
    exact List.mem_iff_getElem.mpr ⟨(r.sbParts d).ix, by simpa [Record.sbRrTrees] using hix, by simp⟩
  have hcon := Record.contour_sideDual hth hkT
  have hclen : (r.slTh₀ d).contour.length = n := RTree.contour_length _
  have hcj : ∀ j, j < n → (r.slTh₀ d).contour.getD j (0, false) =
      ((tItem (r.slTh₀ d) j).node, Record.sideDual (r.slHubRec ops scale r' d N) (tItem (r.slTh₀ d) j).key
        (tItem (r.slTh₀ d) j).sideCode) := by
    intro j hj
    rw [hcon, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    unfold tItem; rw [List.getD_eq_getElem _ _ hj]
  have hmemes : ∀ e ∈ es, ∃ j, j < n ∧ e = (r.slHubKf ops scale r' d N j, (tItem (r.slTh₀ d) j).node,
      Record.sideDual (r.slHubRec ops scale r' d N) (tItem (r.slTh₀ d) j).key (tItem (r.slTh₀ d) j).sideCode,
      NV.1.getD j 0) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact ⟨j, List.mem_range.mp hj, rfl⟩
  have hkf : ∀ j j', r.slHubKf ops scale r' d N j = r.slHubKf ops scale r' d N j' → j = j' := by
    intro j j' h; unfold Record.slHubKf at h; omega
  -- the trees other than the fresh crossings have no items
  have hV := slHubV_nil r d h2 hix hiy hne
  have hS := slHubS₂_nil r d hst
  have hother : ∀ t ∈ rnOther T (r.slHubV d), t = .equality .nil := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h; exact hV v hv
    · obtain ⟨s, hs, ht'⟩ := List.mem_flatMap.mp h
      rw [hS s hs] at ht'; cases ht'
  -- the items of the boxed record
  have hZr : (r.slTh₀ d).ritems = (List.range n).map fun j => tItem (r.slTh₀ d) j := list_eq_range_map_sl _ _
  have hall : T.allItems = ((List.range n).map fun j =>
      (⟨r.slHubKf ops scale r' d N j, some false, (tItem (r.slTh₀ d) j).node⟩ : RItem)) ++
      ((List.range n).reverse.map fun j =>
      (⟨r.slHubKf ops scale r' d N j, some true, (tItem (r.slTh₀ d) j).node⟩ : RItem)) := by
    show (((r.slFin₁ ops scale r' d N).faces.map fun f => (f.1, f.2.1.map (List.map (boxNear (r.slTh₀ d)
      (r.slHubKf ops scale r' d N))), f.2.2)) ++ _).flatMap _ = _
    simp only [Record.slFin₁, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hZ, hZr, List.map_map]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      exact boxNear_hub ops scale r r' d N hk (List.mem_range.mp hj)
    · simp
  have H : RenodeSpot Cat T (r.slHubV d) es n₀ :=
    { vt := slHubBoxed_vt ops scale r r' d N N' hix
      nd := slHubEs_keys ops scale r r' d N N'
      fresh := fun e _ t ht => by rw [hother t ht]; simp [RTree.keys, RForest.keys]
      node := fun e he => by
        obtain ⟨j, hj, rfl⟩ := hmemes e he
        have hg := slRegroupNodes_getD (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour j
          (by rw [hclen]; exact hj)
        rw [hcj j hj] at hg
        rw [← hNVd] at hg
        rcases hg with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
        · exact .inl ⟨h1, h2⟩
        · refine .inr ⟨h1, ?_, ?_, ?_⟩
          · have := hc₀ _ (by rw [hcon]; exact List.mem_map.mpr ⟨tItem (r.slTh₀ d) j, by
              unfold tItem; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, rfl⟩)
            simp only at this ⊢; omega
          · obtain ⟨more, hm⟩ := hNVext
            show NV.1.getD j 0 < r'.program.length
            rw [hm, List.length_append]; omega
          · obtain ⟨more, hm⟩ := hNVext
            show r'.program.getD (NV.1.getD j 0) .empty = _
            rw [hm, List.getD_eq_getElem?_getD, List.getElem?_append_left h3, ← List.getD_eq_getElem?_getD]
            exact h4
      minj := fun e he e' he' hv hv' hm => by
        obtain ⟨j, hj, rfl⟩ := hmemes e he
        obtain ⟨j', hj', rfl⟩ := hmemes e' he'
        have hf : ((r.slTh₀ d).contour.getD j (0, false)).2 = false := by rw [hcj j hj]; exact hv
        have hf' : ((r.slTh₀ d).contour.getD j' (0, false)).2 = false := by rw [hcj j' hj']; exact hv'
        have := slRegroupNodes_inj (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour j j'
          (by rw [hclen]; exact hj) (by rw [hclen]; exact hj') hf hf' hm
        subst this; rfl
      items := fun it hit e he hke _ => by
        obtain ⟨j, hj, rfl⟩ := hmemes e he
        rw [hall] at hit
        rcases List.mem_append.mp hit with h | h
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
          have := hkf _ _ hke; subst this; rfl
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
          have := hkf _ _ hke; subst this; rfl
      backward := hB
      flat := hF
      lo := fun e he => by
        obtain ⟨j, hj, rfl⟩ := hmemes e he
        exact hc₀ _ (by rw [hcon]; exact List.mem_map.mpr ⟨tItem (r.slTh₀ d) j, by
          unfold tItem; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, rfl⟩)
      hi := fun e he hv => by
        obtain ⟨j, hj, rfl⟩ := hmemes e he
        have hg := slRegroupNodes_getD (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour j
          (by rw [hclen]; exact hj)
        rw [hcj j hj, ← hNVd] at hg
        rcases hg with ⟨h1, -⟩ | ⟨-, h2, -, -⟩
        · exact absurd (h1.symm.trans hv) (by decide)
        · exact h2
      low := fun t ht => by
        rw [hother t ht]; exact ⟨fun x hx => by simp [RTree.crossingsKN, RForest.crossingsKN] at hx,
          fun x hx => by simp [RTree.readoutsKND, RForest.readoutsKND] at hx⟩ }
  have hnb₀ : nb ≤ n₀ := by
    obtain ⟨m, hm⟩ := hR3.program
    show nb ≤ (r.slBoxH ops scale d N N').1.program.length
    rw [hm, List.length_append]; omega
  have hnbl : nb ≤ T.program.length := by
    obtain ⟨m, hm⟩ := hSext.program
    obtain ⟨m', hm'⟩ := hR3.program
    rw [hTp, hm, hm', List.length_append, List.length_append]; omega
  have hlink := Record.renoded_oldOccs (K := K) H (fun q hq hq' f hf X => by
    have hSext' : (r.slBoxH ops scale d N N').1.Extends T := ⟨hSext.program, hSext.exprs⟩
    have hTf : T.faces.length = 2 := by
      show ((r.slFin₁ ops scale r' d N).faces.map _ ++ _).length = 2
      simp [Record.slFin₁]
    have hc : Record.faceContent T f < (r.slBoxH ops scale d N N').1.exprs.length := by
      rw [hTf] at hf
      rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
      · show (r.slRf₃ ops scale d N).2.node < _
        exact lt_of_lt_of_le hn₂ hR3.length_le
      · exact hnD
    exact (Record.absent_of_prefix hCat hNew hK hWG hSext' (by unfold Record.ExprsBackward; rw [hTe]; exact hEB)
      (by unfold Record.Covered; rw [hTe, hTp]; exact hcov) hc hq hq').1 X) hnb₀ hnbl
  rwa [Record.slHubDone_eq_renoded ops scale r r' d N N' hix hZ hk] at hlink

set_option maxHeartbeats 1000000 in
/-- **The last retirement of the final digon: the old nodes occur only where they occurred**, from the record before
it to the record after the move, the nodes below `nb` taken as old, `nb` at most the length of the program. -/
theorem SLHubFacts.lastMerge_oldOccs {ops : KitFormOps K Kt letters bank Gen} {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} {r r' : Record} {d N N' : ℕ} (H : SLHubFacts Cat K ops scale r r' d N N')
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hwt : r'.WellTyped K) (hcov : r'.Covered Cat K) (hB : Backward r'.program)
    (h2 : r.vertexTrees.length = 2) (hix : (r.sbParts d).ix < r.vertexTrees.length)
    (hiy : (r.sbParts d).iy < r.vertexTrees.length) (hne : (r.sbParts d).ix ≠ (r.sbParts d).iy)
    (hst : ∀ s ∈ r.stretches, s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d)
    (hr : PlusRunInvW Cat K (r.slHubDone ops scale r' d N N')) {nb : ℕ} (hnb : nb ≤ r'.program.length) :
    Record.OldOccs Cat K nb (r.slHubDone ops scale r' d N N') r' := by
  set s := r.slHubDone ops scale r' d N N' with hs
  set ps := r.slPsH ops scale r' d N N' with hps
  have hT := slHubDone_trees ops scale r r' d N N' hst
  have hV := slHubV_nil r d h2 hix hiy hne
  have hcrS : Record.crossingItems s = ps := by
    unfold Record.crossingItems
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, crossingsKN_fresh]; rfl
  have hrdS : Record.readoutItems s = [] := by
    unfold Record.readoutItems
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, readoutsKND_fresh]; rfl
  have hinvS : Record.crossingInvs s = ps.map fun x => (x.1, true) := by
    unfold Record.crossingInvs
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, crossingsKI_fresh]; rfl
  have hkeys := Record.slPsH_keys ops scale r r' d N N'
  have hall : ∀ x ∈ ps.map (fun x => (x.1, true)), x.2 = true := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl
  obtain ⟨tB, htB⟩ := H.trackW
  obtain ⟨tD, htD⟩ := H.trackD
  have hp : s.program = r'.program := rfl
  have he : s.exprs = r'.exprs := rfl
  have hlen : s.faces.length = 2 := rfl
  refine Record.slFinal_lastMerge_oldOccs ops test scale hop hf hN hN' (s := s) (ps := ps) htr hp he hlen (hWL _) (hOW _)
    (wellTyped_congr_wlp hp he hwt) (by unfold Record.Covered; rw [he, hp]; exact hcov) hF hB rfl rfl H.n₂ H.nD
    (Record.slPsH_snd ops scale r r' d N N') H.nVp (fun x hx => by rw [hcrS]; exact hx) htB htD
    (fun κ p p' h₁ h₂ => by rw [hcrS] at h₁ h₂; exact snd_eq_of_nodup_fst_sl hkeys h₁ h₂)
    (fun κ p h₁ => by rw [hcrS] at h₁; rw [hinvS]; exact ⟨true, lookup_all_true_sl hall
      (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) h₁)⟩)
    (fun κ p h₁ => by rw [hcrS] at h₁; exact H.crl _ h₁) hkeys
    (fun x hx => by rw [hinvS]; exact lookup_all_true_sl hall (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) hx))
    (vacPair_far_near_nodup hkeys) H.cover ?keyed ?tgt
    (fun κ p h₁ => by rw [hcrS] at h₁; exact List.mem_map_of_mem (f := Prod.fst) h₁)
    (fun κ v h₁ => by
      rw [hinvS] at h₁
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp h₁
      simp only [Prod.mk.injEq] at ex
      rw [← ex.1]; exact List.mem_map_of_mem hx)
    hrdS ?codes ?roots hr hnb
  case keyed =>
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots, htB.reading]; exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [readingSlots_eq_itemSlots, htD.reading]; exact itemSlots_keyed_nd _ _ htD.keyed κ c
  case tgt =>
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]
      exact Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) (wellTyped_congr_wlp hp he hwt)
        (by unfold Record.Covered; rw [he, hp]; exact hcov) hq _ htB.legs
    · rw [if_neg (by decide)]
      exact Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) (wellTyped_congr_wlp hp he hwt)
        (by unfold Record.Covered; rw [he, hp]; exact hcov) hq _ htD.legs
  case codes =>
    intro fx fx' hfx hfx' e he' e' he'' hc
    have lt : ∀ g, (g = 0 ∨ g = 1) → g < s.faces.length := by
      rintro g (rfl | rfl) <;> rw [hlen] <;> decide
    exact hr.codes fx fx' e e' he' he'' (lt fx hfx) (lt fx' hfx') hc
  case roots =>
    intro p hp'
    have hnode : ∃ x ∈ ps, p = x.2 := by
      rcases mem_itemNodes.mp hp' with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
        have hit' : it ∈ slFarIts ps ++ (slNearIts ps).reverse := by
          simpa [Record.allItems, s, Record.slHubDone] using hit
        rcases List.mem_append.mp hit' with h | h
        · unfold slFarIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨x, hx, rfl⟩
        · unfold slNearIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h); exact ⟨x, hx, rfl⟩
      · rw [hcrS] at h₁; exact ⟨_, h₁, rfl⟩
      · rw [hrdS] at h₁; cases h₁
    obtain ⟨x, hx, rfl⟩ := hnode
    exact H.roots x hx


end Pieces

section Stage

variable {k : ℕ} {Pr : Presentation k k} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

/-- **The closed tree of the hub put into its box: the old nodes occur only where they occurred**, from the record
with the closed tree of the hub as one tree, keeping the runs of the diagram, to the record with it in its box, the
nodes below `nb` taken as old, `nb` at most the length of the program of the record before the move. -/
theorem slHubTreeBoxed_oldOccs (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hla : Cat.LettersApart) (htr : Cat.TransColour)
    (hFC : Cat.FlatCat) (hAt : SLHubBoxAt D Cat K Kt letters decs PM ops test scale) :
    ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
      shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
      r.graph.slFinal d = true →
      r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      PlusRunInvW Cat K (r.slHubRec ops scale r' d N) → ∀ nb ≤ r.program.length,
        Record.OldOccs Cat K nb (r.slHubRec ops scale r' d N) (r.slHubBoxed ops scale r' d N N') := by
  intro x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN' hr nb hnb
  have hI := hH.1
  obtain ⟨hi, hkeys, hslot, hread, hinj, hfk, hfr, hE, hnodes⟩ :=
    slHubRec_link_inputs D Cat K Kt letters decs PM ops test scale hWL hOW x r r' d N hH ha hR hop hH' hcov' hfin hside
  obtain ⟨wp, hP, hW, hshape, hNch, hcbox, hcdisj, hnew⟩ :=
    hAt x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  have hn₀ : (r.sbParts d).sLL.2.length ≤ (r.slHubRec ops scale r' d N).program.length := by
    have h1 := Record.sl_sLL_le hI d
    show _ ≤ r'.program.length
    rw [hmore, List.length_append]; omega
  have hnbL : nb ≤ (r.sbParts d).sLL.2.length := le_trans hnb (Record.sb_le_sLL (d := d) hI)
  unfold Record.slHubBoxed
  cases hne0 : (r.slHubTree d).isEmptyEquality
  · -- the box regrouped along the contour of the closed tree
    obtain ⟨hne, hnd0, hcl, hk, hmine, hRext, hT, hsome, hcol, hok, hw, hw₀, hnorm, hBk, hcov⟩ :=
      slHubBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    obtain ⟨hM, hM'⟩ := hshape hne0
    have hns : (r.slHubTree d).ReadoutsNodeShape (r.slHubRec ops scale r' d N).program :=
      Record.slHubTree_readoutsNodeShape hI hR hNS d ⟨more, hmore⟩
    have hbox := coarseBox_treeBoxed_inputs (Cat := Cat) ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
      (r.slStubs d) (r.slRf₃ ops scale d N).1 hne hnd0 hcl hk hmine hRext hT hsome hcol hok hw hw₀ hnorm hFC hBk
      hcov hns hn₀ hM hM'
    rw [← slBoxH_eq ops scale r d N N' hne0] at hbox
    exact Record.treeBoxed_oldOccs_of_box hi hkeys hslot hBk hread hinj hfk hfr hla htr hE (hnodes _) hn₀ hbox wp hP
      hW hNch hcbox hcdisj hnew hr hnbL
  · -- the box with no legs
    obtain ⟨hcs, hnd0, hk, hmine, hRext, hT, hsome, hw₀⟩ :=
      slHubBox_unit_inputs D Cat K Kt letters decs PM ops test scale laws hBF hWL hOW x r r' d N N' hH ha hR
        hop hH' hcov' hfin hside hN hN' hne0
    obtain ⟨xb, ta, hx, hs, hwb, hF, hRr, hG⟩ := unitCoarse_facts (Cat := Cat) ops (r.slTh₀ d) (r.slStubs d)
      (r.slRf₃ ops scale d N).1 hcs hnd0 hk hmine hRext hT hsome hw₀ hn₀
    have hbox := treeBoxed_inputs_of_facts hn₀ hx hs hwb hF hRr hG
    rw [← slBoxH_eq_unit ops scale r d N N' hne0] at hbox
    exact Record.treeBoxed_oldOccs_of_box hi hkeys hslot hH'.1.backward hread hinj hfk hfr hla htr hE (hnodes _) hn₀
      hbox wp hP hW hNch hcbox hcdisj hnew hr hnbL


/-- **The re-noding of the fresh crossings of the hub: the old nodes occur only where they occurred**, from the record
with the closed tree of the hub in its box to the record before the last retirement, the nodes below `nb` taken as
old, `nb` at most the length of the program of the record before the move. -/
theorem slHubRenode_oldOccs (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hF : Cat.FlatCat)
    (hKeys : SLHubKeys D Cat K Kt letters decs PM ops test scale) :
    ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
      PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
      shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
      r.graph.slFinal d = true →
      r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' → ∀ nb ≤ r.program.length,
        Record.OldOccs Cat K nb (r.slHubBoxed ops scale r' d N N') (r.slHubDone ops scale r' d N N') := by
  intro x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN' nb hnb
  obtain ⟨hk, hkT, hk₁⟩ := hKeys x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN'
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  have h4 : r.graph.count = 4 := by
    obtain ⟨-, hg, -, -, hcase'⟩ := shadedLeafOp_some ops test scale hop
    have hvt : r'.vertexTrees = [] := by
      rcases hcase' with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
      · exact hv
      · rw [hfin] at hf'; cases hf'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
    have h0 := count_zero_of_denotes hden' hu' hvt
    have := slCode_count hde ha
    rw [← hg, h0] at this; omega
  obtain ⟨h2, hst⟩ := sl_final_layout hde hu hI ha hfin h4
  have hnb₃ : nb ≤ (r.slRf₃ ops scale d N).1.program.length := by
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    obtain ⟨m₃, hm₃⟩ := Record.slRf₃_prog ops scale r d N
    rw [hm₃, hm₀]; simp only [List.length_append]; omega
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, hbox, hbe, hc₀⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨hX, ⟨more, hmore⟩⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
    (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hSext : (r.slBoxH ops scale d N N').1.Extends r' := by
    obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hX
    exact ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  exact Record.slHubBoxed_renode_oldOccs ops scale r r' d N N' hCat hNew hK hF h2 hS.ix_lt hS.iy_lt hS.ix_ne hst
    (sl_final_reading hH ha hfin hside) hk hkT hc₀ hSext ⟨more, by rw [hp']; exact hmore⟩
    (slRetBox_wlpGood hbox) hok.sound.1 hbe hbox.sound.1 hI'.backward hI'.exprBackward hcov' hnb₃

set_option maxHeartbeats 2000000 in
/-- **The final digon: the old nodes occur only where they occurred**, from the record before the box to the record
after the move: the box of the leaf, the first retirement, the closed tree of the hub made one tree, put into its box
and its fresh crossings re-noded, and the last retirement, the nodes below `nb` taken as old, `nb` at most the length
of the program of the record before the move. -/
theorem slBoxFinalOccs_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hla : Cat.LettersApart) (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hBoxO : SLBoxOccs D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedFactsFinal D Cat K Kt letters decs PM ops test scale)
    (hKeys : SLHubKeys D Cat K Kt letters decs PM ops test scale)
    (hAt : SLHubBoxAt D Cat K Kt letters decs PM ops test scale)
    (hHubFacts : SLHubFactsFinal D Cat K Kt letters decs PM ops test scale) :
    SLBoxFinalOccs D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hpre nb hnb
  obtain ⟨⟨N, hN⟩, -, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  obtain ⟨N', hN'⟩ : ∃ N', test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' := by
    rcases hcase with ⟨-, h, -⟩ | ⟨hf', -⟩
    · exact h
    · rw [hfin] at hf'; cases hf'
  have hI := hH.1
  have hI' := hH'.1
  -- the box of the leaf
  have hbox := hBox x r r' d N hH ha (fun _ => hside) hPG hR hNS hFCG hop hH' hcov' hN hpre
  have O₁ := hBoxO x r r' d N hH ha (fun _ => hside) hPG hR hNS hFCG hop hH' hcov' hN hpre nb hnb
  -- the first retirement
  obtain ⟨hflen, hW0⟩ := sl_final_shape ops test scale hH ha hop hH' hfin
  have Fa := hFacts hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH ha hPG hR hFCG hop hH' hcov' hfin hside hN
  obtain ⟨tB, htB⟩ := Fa.trackW
  obtain ⟨tD, htD⟩ := Fa.trackD
  have hnbS : nb ≤ (r.slBoxRec ops scale r' d N).program.length := by
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    obtain ⟨m₃, hm₃⟩ := Record.slRf₃_prog ops scale r d N
    obtain ⟨m, hm⟩ := Fa.ext.program
    rw [hm, hm₃, hm₀]; simp only [List.length_append]; omega
  have O₂ := Record.slFinal_firstMerge_oldOccs ops scale hflen hW0 htr Fa.ext Fa.wordsListed Fa.oldWords Fa.typed
    Fa.covered hF Fa.backward Fa.n₂ Fa.nD Fa.nVp Fa.zn Fa.zk Fa.i₀ htB htD Fa.cu Fa.crl Fa.disj Fa.keys Fa.nd Fa.cover
    Fa.fresh Fa.roots hbox hnbS
  have h₁ := Fa.firstMerge hflen hW0 htr hF hbox
  -- the row of the hub
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  obtain ⟨-, -, hk₁⟩ := hKeys x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN'
  have hRI := Record.slHubRec_rerootItems ops scale r r' d N hside hS.ix_lt hS.ix_ne hI.stretchesKeyed.1
    (sl_sbE_ne hde hu ha) hk₁
  have hTB := slHubTreeBoxed_of laws hK hBF hWL hOW hla htr hF hAt x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov'
    hfin hside hN hN'
  have hSteps := slHubBoxSteps_of laws hK PL M hbl hBF hCat hNew hF hKeys (slHubTreeBoxed_of laws hK hBF hWL hOW hla
    htr hF hAt)
  obtain ⟨-, -, hRN⟩ := hSteps x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  have hW₁ := plusRunInvW_of_links (rs := [r.slHubRec ops scale r' d N]) h₁
    (.cons_cons (Record.RunLink.reroot hRI) (.singleton _))
  simp only [List.getLastD_cons, List.getLastD_nil] at hW₁
  have hW₂ := plusRunInvW_of_links (rs := [r.slHubBoxed ops scale r' d N N']) hW₁ (.cons_cons hTB (.singleton _))
  simp only [List.getLastD_cons, List.getLastD_nil] at hW₂
  have hW₃ := plusRunInvW_of_links (rs := [r.slHubDone ops scale r' d N N']) hW₂ (.cons_cons hRN (.singleton _))
  simp only [List.getLastD_cons, List.getLastD_nil] at hW₃
  have O₃ : Record.OldOccs Cat K nb (r.slFin₁ ops scale r' d N) (r.slHubRec ops scale r' d N) := hRI.oldOccs
  have O₄ := slHubTreeBoxed_oldOccs laws hK hBF hWL hOW hla htr hF hAt x r r' d N N' hH ha hPG hR hNS hFCG hop hH'
    hcov' hfin hside hN hN' hW₁ nb hnb
  have O₅ := slHubRenode_oldOccs laws hK PL M hbl hBF hCat hNew hF hKeys x r r' d N N' hH ha hPG hR hNS hFCG hop hH'
    hcov' hfin hside hN hN' nb hnb
  -- the last retirement
  have h4 : r.graph.count = 4 := by
    obtain ⟨-, hg, -, -, hcase'⟩ := shadedLeafOp_some ops test scale hop
    have hvt : r'.vertexTrees = [] := by
      rcases hcase' with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
      · exact hv
      · rw [hfin] at hf'; cases hf'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
    have h0 := count_zero_of_denotes hden' hu' hvt
    have := slCode_count hde ha
    rw [← hg, h0] at this; omega
  obtain ⟨h2, hst⟩ := sl_final_layout hde hu hI ha hfin h4
  have hnbR : nb ≤ r'.program.length := by
    obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
    obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
    rw [hmore, hm₀]; simp only [List.length_append]; omega
  have O₆ := (hHubFacts x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN').lastMerge_oldOccs hop hfin hN
    hN' htr hF hWL hOW hI'.typed hcov' hI'.backward h2 hS.ix_lt hS.iy_lt hS.ix_ne hst hW₃ hnbR
  exact O₁.trans (O₂.trans (O₃.trans (O₄.trans (O₅.trans O₆))))

end Stage

end SymPlGH.Paper.Section14Record
