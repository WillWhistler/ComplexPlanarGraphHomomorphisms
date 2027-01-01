module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsContourSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix

/-!
# The final digon: the re-noding of the fresh crossings of the hub keeps the runs (Lemma
14.39(d))

The boxed record of the hub (`Record.slHubBoxed`) with the emptied trees, the fresh crossings of the hub and their new
nodes (`Record.slHubEs`) is a place for the re-noding (`RenodeSpot`): the new node of an entry is its node where the
entry reads no dual (the contour lists the sides the items read, `Record.contour_sideDual`) and else a new node
holding the dual (`slRegroupNodes_getD`, `slRegroupNodes_inj`), above every node of the box; and no node written
after the box occurs in the contents (`Record.absent_of_prefix`). So the re-noding keeps the runs of the diagram and
leads to the record before the last retirement (`Record.slHubBoxed_renodeLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

set_option maxHeartbeats 2000000 in
/-- **The re-noding of the fresh crossings of the hub keeps the runs of the diagram** (see the head of the file). -/
theorem Record.slHubBoxed_renodeLink (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record)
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
    (hB : Backward r'.program) (hEB : r'.ExprsBackward) (hcov : r'.Covered Cat K) :
    Record.RunLink Cat K (r.slHubBoxed ops scale r' d N N') (r.slHubDone ops scale r' d N N') := by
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
  have hlink := Record.renoded_runLink (K := K) H (fun q hq hq' f hf X => by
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
      (by unfold Record.Covered; rw [hTe, hTp]; exact hcov) hc hq hq').1 X)
  rwa [Record.slHubDone_eq_renoded ops scale r r' d N N' hix hZ hk] at hlink

end SymPlGH.Paper.Section14Record
