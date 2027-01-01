module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassOldRec

/-!
# The pass of a deleted corner below a crossing by the inverse passage (Theorem 14.10, `Clearing`; Lemma 14.23)

Let a crossing `κ` by the inverse passage on the node `p` lie directly above the corner leaf of `k`. The pass of
the record with the corner leaf set apart (`Record.passHidden`) is a pass by a new crossing `K' = r.keyBound` on
the string `Y` of the moved stretch; with the concatenation `cat p Y` written after its program it reads the pass by
a new crossing, carries the crossings of `r` and `K'`, and the concatenation occurs nowhere in it
(`passHidden_passRec_crossT`). So the pass at `k` keeps the invariant of the expansion and the cover of the faces
(`plusInvCover_passRec_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem substCorner_list_crossT (cn κ p' : ℕ) : ∀ ts : List RTree,
    ((ts.map (RTree.substCorner cn (passX cn κ p'))).flatMap RTree.crossT).Perm
      (ts.flatMap RTree.crossT ++ List.replicate (cornerCount cn ts) (κ, p', true))
  | [] => by simp [cornerCount]
  | t :: ts => by
    simp only [List.map_cons, List.flatMap_cons, cornerCount, List.count_append]
    refine ((RTree.substCorner_crossT cn κ p' t).append (substCorner_list_crossT cn κ p' ts)).trans ?_
    rw [List.replicate_add]
    simp only [List.append_assoc, cornerCount]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem substCorner_list_readouts (cn κ p' : ℕ) : ∀ ts : List RTree,
    (ts.map (RTree.substCorner cn (passX cn κ p'))).flatMap RTree.readoutsKND = ts.flatMap RTree.readoutsKND
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, List.flatMap_cons, RTree.substCorner_readoutsKND, substCorner_list_readouts cn κ p' ts]

section Below

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {k : ℕ}

/-- **The crossings of the pass of the record with the corner leaf set apart**: those of `r` and the new crossing. -/
theorem passHidden_passRec_crossT (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1) :
    (((r.passHidden k).passRec k).trees.flatMap RTree.crossT).Perm
      (r.trees.flatMap RTree.crossT ++ [(r.keyBound, (r.passWy k).2, true)]) := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  have hf₀ : (r.passHidden k).passFresh k = true := passHidden_passFresh
  refine ((passRec_trees_perm hS₀ hs₀).flatMap_right _).trans ?_
  rw [List.flatMap_append]
  rw [show (r.passHidden k).passTree k = _ from funext (passTree_true hf₀), passHidden_passKey, passHidden_passNode,
    passHidden_passCn]
  refine ((substCorner_list_crossT _ _ _ _).append_right _).trans ?_
  rw [show cornerCount (r.passCn k) ((r.passHidden k).vertexTrees.map Prod.snd) = 1 by
    have := passCount_fresh hS₀ hs₀ hf₀; rwa [passHidden_passCn] at this]
  have e := passHidden_crossT (r := r) (k := k)
  rw [Record.trees_split, Record.trees_split, List.flatMap_append, List.flatMap_append] at e
  have e' : (r.passHidden k).stretchTrees = r.stretchTrees := rfl
  rw [e'] at e
  have e2 := List.append_cancel_right e
  rw [Record.trees_split, List.flatMap_append, ← e2, e']
  simp only [List.replicate_one, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem passHidden_readouts (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1) (x : ℕ × ℕ × ℕ) :
    x ∈ Record.readoutItems ((r.passHidden k).passRec k) ↔ x ∈ Record.readoutItems r := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  have hf₀ : (r.passHidden k).passFresh k = true := passHidden_passFresh
  unfold Record.readoutItems
  rw [((passRec_trees_perm hS₀ hs₀).flatMap_right _).mem_iff, List.flatMap_append]
  rw [show (r.passHidden k).passTree k = _ from funext (passTree_true hf₀), substCorner_list_readouts]
  have e : ((r.passHidden k).vertexTrees.map Prod.snd).flatMap RTree.readoutsKND ++
      (r.passHidden k).stretchTrees.flatMap RTree.readoutsKND = Record.readoutItems r := by
    rw [← passHidden_readoutItems (k := k)]; unfold Record.readoutItems; rw [Record.trees_split, List.flatMap_append]
  rw [e]; rfl

/-- **The pass below a crossing by the inverse passage keeps the invariant of the expansion and the cover of the
faces.** -/
theorem plusInvCover_passRec_inv (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    {c : ℕ} (hFs : r.FormsSoundOff K Kt c) (hc : (r.passCupFace k).2.2 ≠ c)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    {κ p : ℕ} (hfd : r.passFound k = some (κ, p, true)) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    (PlusInv Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k)) ∧
      ∀ q < r.program.length, Record.SharedLeaf K (r.passRec k) q ↔ Record.SharedLeaf K r q := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  have hf₀ : (r.passHidden k).passFresh k = true := passHidden_passFresh
  have hSP₀ := (passRec_stageInv_off hS₀ (passHidden_formsSoundOff (k := k) hFs) hs₀ hc hK hdim PL M).1
  have hR₀ := plusInvCover_passRec_fresh hS₀ hs₀ hf₀ hF htr hCat hNew hK (hWL _) (hOW _) hSP₀ hform hkW
    (passHidden_plusInvCover hP)
  have hpc : r.passPc k = ((r.passWy k).1 ++ [.cat p (r.passWy k).2], κ, (r.passWy k).1.length, false) := by
    unfold Record.passPc; rw [hfd]; rfl
  have hWs : r.passWs k = (r.passWy k).1 ++ [.cat p (r.passWy k).2] := by unfold Record.passWs; rw [hpc]
  have hnode' : r.passNode k = (r.passWy k).1.length := by unfold Record.passNode; rw [hpc]
  have hR₀prog : ((r.passHidden k).passRec k).program = (r.passWy k).1 := by
    rw [passRec_program hs₀.fz_ne, passHidden_passWs]
  set B := ((r.passHidden k).passRec k).pushWords [.cat p (r.passWy k).2] with hBdef
  have hGrow : Record.ProgGrow ((r.passHidden k).passRec k) B := ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hB := plusInvCover_extend hCat hNew hK hSP₀.growInv hGrow hR₀
  have E : Record.ExtOK Cat K ((r.passHidden k).passRec k) B := ⟨hCat, hNew, hK, hSP₀.growInv, hR₀.1.covered, hGrow⟩
  have hBprog : B.program = (r.passWy k).1 ++ [.cat p (r.passWy k).2] := by
    show ((r.passHidden k).passRec k).program ++ _ = _; rw [hR₀prog]
  have hprog : B.program = (r.passRec k).program := by rw [hBprog, passRec_program hs.fz_ne, hWs]
  obtain ⟨⟨m, hm⟩, -, hY, -, -⟩ := passWy_facts hS hs
  obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hfd
  have hkB : ((B.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [List.map_flatMap]; simp only [RTree.passCrossT_keys]
    exact (List.nodup_append.mp ((flatMap_keys_perm_split _).nodup_iff.mp hSP₀.keysNodup)).1
  have hsh₀ : ∀ q < r.program.length, Record.SharedLeaf K B q ↔ Record.SharedLeaf K r q := by
    intro q hq
    have hq₀ : q < ((r.passHidden k).passRec k).program.length := by rw [hR₀prog, hm, List.length_append]; omega
    exact (E.shared hq₀).trans ((passRec_shared_grown hS₀ hs₀ hf₀ q).trans
      ((passGrown_shared hS₀ hs₀ hf₀ hCat hNew hK (passHidden_plusInvCover (Cat := Cat) hP).1.covered hq).trans
        (passHidden_shared q)))
  refine (fun H => ⟨H.1, fun q hq => (H.2 q).trans (hsh₀ q hq)⟩) (plusInvCover_passRec_of_fresh hF hS hs hfd hkW B (r.passWy k).2 hB hprog
    (passRec_exprs_hidden hS hs hcn hfd hkW).symm ?_ ?_ ?_ hkB (passHidden_readouts hS hs hcn) ?_ ?_ ?_ ?_ ?_ ?_)
  · show ((r.passHidden k).passRec k).forms = _
    rw [passRec_forms hs₀.fz_ne, passRec_forms hs.fz_ne]; rfl
  · show ((r.passHidden k).passRec k).faces = _
    rw [passRec_faces hs₀.fz_ne]; simp only [show ∀ g, (r.passHidden k).passE k g = r.passFreshE k (r.passWy k).2 g from fun g => funext (passHidden_passE g)]; rfl
  · intro x
    show x ∈ ((r.passHidden k).passRec k).trees.flatMap RTree.crossT ↔ _
    rw [(passHidden_passRec_crossT hS hs hcn).mem_iff, List.mem_append, List.mem_singleton]
  · rw [hnode', hBprog]; simp
  · rw [hnode']; exact hY
  · rw [hnode', hm, List.length_append]; omega
  · rw [hnode', hBprog]; simp
  · rw [hprog, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  · rw [hnode']
    exact E.absent (by rw [hR₀prog]) (by rw [hBprog]; simp)

end Below

end SymPlGH.Paper.Section14Record
